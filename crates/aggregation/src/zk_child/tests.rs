//! The zk child's tests: its constants against the native verifier's, and `verify_sub_zk` in a zk leaf on zk-mode
//! proofs of a small program, honest and tampered.

use super::*;
use crate::cells::count;
use crate::hints::Hints;
use crate::tree::tests::{test_program, test_witness};
use crate::tree::{kbc_of, leaf_witness_zk, zk_guests};
use entries::{ZK_STREAM_CAP, entries};
use isa::{Program, Prover};
use lean_vm_core::StableProver;
use lean_vm_core::cpu::{execute, public_input_bytes, to_scalar};
use verifier::layout::N_TABLES;
use verifier::{MAX_LOG_INV_RATE, MAX_STACKED_LOG, MIN_STACKED_LOG};

/// A zk-mode proof at `log_inv_rate` of transaction `seed` of the test program of `steps` steps: the program, the
/// public input's bytes, the public input and the proof.
pub(crate) fn zk_proof(seed: u64, steps: usize, log_inv_rate: usize) -> (Program, [u8; 32], [F192; 2], Vec<u8>) {
    let program = test_program(steps);
    let (w, public_input) = test_witness(seed);
    let witness = vec![("secret".to_string(), vec![w])];
    let mut randomness = verifier::zk::ZkStream::new([seed as u8; 32]);
    let (proof, _) =
        lean_vm_core::cpu::prove_zk(&program, &witness, public_input, log_inv_rate, &mut randomness).unwrap();
    (program, public_input_bytes(&public_input), public_input, proof)
}

/// [`zk_proof`] at the rate TzEL's children have, 1/16.
pub(crate) fn zk_child(seed: u64, steps: usize) -> (Program, [u8; 32], [F192; 2], Vec<u8>) {
    zk_proof(seed, steps, 4)
}

/// The small program's child shapes the guest's tests run on, by steps, at 1/16: 1024 steps make a zk stack of `2^20`
/// words and a bus GKR of even depth (18: `verify_bus_gkr_zk`'s root-most layer of four children), 512 steps a stack
/// of `2^19` and an odd depth (17: its root-most layer of two). `the_test_shapes_cover_both_bus_parities` checks it.
///
/// TzEL's 11 shapes run the same tests in `tzels_shapes_pass_the_zk_leafs_tests`, ignored: it needs TzEL's proofs.
const STEPS: [usize; 2] = [1024, 512];

/// The bus GKR's depth of a child of `child`'s shape: `log_2` of its push blocks' rows, rounded up, as the guest
/// computes it (`g_bus_mu`).
fn bus_depth(child: &ZkChild) -> usize {
    let rows = std::array::from_fn(|t| child.table_rows[t] as usize);
    let push = lean_vm_core::cpu::layout_of(child.kbc, child.log_memory, rows).push;
    let total: usize = push.iter().map(|block| 1 << block.kappa).sum();
    total.next_power_of_two().ilog2() as usize
}

/// The shapes that admit `children` alone.
pub(crate) fn shapes(children: Vec<ZkChild>) -> ZkShapes {
    ZkShapes {
        children: Box::leak(children.into_boxed_slice()),
    }
}

/// The proof's front scalars, as the guest's stream holds them, up to the zk stream's capacity.
fn front_stream(proof: &[u8]) -> Vec<F192> {
    let mut stream: Vec<F192> = proof
        .as_chunks::<24>()
        .0
        .iter()
        .take(ZK_STREAM_CAP)
        .map(|b| {
            let word = |at: usize| u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
            F192::new(word(0), word(8), word(16))
        })
        .collect();
    stream.resize(ZK_STREAM_CAP, F192::ZERO);
    stream
}

/// A zk leaf over `children` (each a public input and a proof) of `program`, its witness made with `hint_shapes`,
/// forged by `forge`, and run in the leaf of `guest_shapes`: Ok with its cycles if the leaf accepts.
fn run(
    program: &Program,
    children: &[([F192; 2], Vec<u8>)],
    hint_shapes: &ZkShapes,
    guest_shapes: &ZkShapes,
    forge: impl FnOnce(&mut Hints),
) -> Result<usize, String> {
    let (leaf, mut hints) = leaf_witness_zk::<StableProver>(program, [F192::ZERO; 2], children, hint_shapes)
        .map_err(|e| format!("{e:?}"))?;
    forge(&mut hints);
    let guests = zk_guests(kbc_of(program), guest_shapes);
    let statement = leaf.statement(guests, crate::tree::zk_iv(program));
    let execution = execute(&guests.leaf, &hints.0, statement).map_err(|e| e.to_string())?;
    assert!(
        execution.unconstrained_reads.is_empty(),
        "the leaf reads unwritten cells"
    );
    Ok(execution.cycles)
}

/// Every candidate shape, rates outer and sizes inner as upstream orders its tables; `None` where the zk table has no
/// entry.
fn candidates() -> Vec<Option<ZkShape>> {
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .flat_map(|r| (MIN_STACKED_LOG..=MAX_STACKED_LOG).map(move |m| ZkShape::new(m, r)))
        .collect()
}

/// Every zk-mode shape meets the guest's assumptions, and differs from the plain one only in its query counts and its
/// level 0's padding and salt.
#[test]
fn zk_shapes_fit_the_guest() {
    for (i, cand) in candidates().into_iter().enumerate() {
        let (r, m) = (
            MIN_LOG_INV_RATE + i / (MAX_STACKED_LOG - MIN_STACKED_LOG + 1),
            MIN_STACKED_LOG + i % (MAX_STACKED_LOG - MIN_STACKED_LOG + 1),
        );
        let Some(zk) = cand else {
            assert!(verifier::whir_zk_queries(m, r).is_none());
            continue;
        };
        zk.check();
        let plain = verifier::derive_config(m, r).unwrap();
        assert_eq!(zk.folds, plain.folds);
        assert!(zk.queries.iter().zip(plain.queries).all(|(z, p)| z >= p));
        assert_eq!(zk.padding, zk.queries[0] + verifier::ZK_PADDING_EXTRA);
    }
}

/// TzEL's guest maps: the zk tables land beside upstream's, the caps they share only grow, and nothing else of
/// upstream's changes.
#[test]
fn zk_tables_extend_upstreams_map() {
    const CAPS: [&str; 5] = [
        "LIG_POS_CAP",
        "QUERY_WINDOWS_CAP",
        "LIG_LOG_MSG_COLS_CAP",
        "YR_LOG_CAP",
        "LIG_ROW_CAP",
    ];
    for kbc in [entries::TZEL_KBC] {
        let before = crate::placeholders::placeholder_map(kbc);
        let map = zk_placeholder_map(kbc, &ZkShapes::TZEL);
        let sizes = ZkShapes::TZEL.sizes().count();
        assert_eq!(
            ints(&map, "ZLIG_VALID"),
            vec![1; sizes],
            "every TzEL size has a zk opening"
        );
        for (k, v) in &before {
            let (old, new) = (v, &map[k]);
            if CAPS.iter().any(|cap| k == &format!("{cap}_PLACEHOLDER")) {
                assert!(new.parse::<usize>().unwrap() >= old.parse().unwrap(), "{k} shrank");
            } else {
                assert_eq!(new, old, "{k} changed");
            }
        }
    }
}

/// Every baked entry is the native verifier's zk stack for its shape: TzEL's, at its programs' one size.
#[test]
fn the_baked_lane_maps_are_the_native_zk_stacks() {
    for kbc in [entries::TZEL_KBC] {
        let map = zk_placeholder_map(kbc, &ZkShapes::TZEL);
        let baked = entries(kbc, &ZkShapes::TZEL);
        let get = |name: &str| ints(&map, name);
        let (midx, koff, cols) = (get("ZKE_MIDX"), get("ZKE_KOFF"), get("ZKE_COLS"));
        let n_cols = cols.len() / baked.len();
        let key_len = get("ZKE_KEY").len() / baked.len();
        assert_eq!(key_len, N_TABLES + 5);
        for (e, child) in baked.iter().enumerate() {
            let key = &get("ZKE_KEY")[e * key_len..][..key_len];
            let words = [child.log_memory as u64]
                .into_iter()
                .chain(child.table_rows)
                .chain([child.log_inv_rate as u64])
                .chain(child.counts.map(|c| c as u64));
            assert!(key.iter().map(|&w| w as u64).eq(words), "entry {e}'s key");
            let (stack, offsets) = child.zk_stack().unwrap();
            assert_eq!(midx[e] + ZkShapes::TZEL.sizes().start(), stack.stack_log);
            assert_eq!(koff[e], stack.keys_offset);
            let native: Vec<usize> = offsets.iter().map(|&o| o as usize).collect();
            assert_eq!(cols[e * n_cols..][..n_cols], native[..]);
        }
    }
}

/// The baked entry depends on nothing of the program but what its proofs announce and its bytecode's size: on a real
/// proof of the small program, the native verifier lays out the entry's zk stack, and the program's own bytecode the
/// entry's column offsets.
///
/// The front scalars the bake counts for the entry (a dry walk of its shape, asserted under `ZK_STREAM_CAP`) are
/// those the real proof's verification reads.
#[test]
fn the_baked_entry_is_the_native_verifiers_stack() {
    for steps in STEPS {
        let (program, bytes, pi, proof) = zk_child(1, steps);
        let ok = shapes(vec![ZkChild::announced(&program, &pi, &proof).unwrap()]);
        let child = check::entry_is_native(&program, &pi, &proof, &ok).expect("the entry is the native stack");
        let other = ZkChild {
            log_memory: child.log_memory + 1,
            ..child
        };
        assert!(
            check::entry_is_native(&program, &pi, &proof, &shapes(vec![other])).is_err(),
            "another entry"
        );
        let summary = verifier::verify_execution_zk(program.bytecode(), &bytes, &proof).unwrap();
        assert_eq!(child.front_scalars(), summary.read.scalars.len(), "{steps} steps");
    }
}

/// The two test shapes take both of `verify_bus_gkr_zk`'s branches, at two stack sizes.
#[test]
fn the_test_shapes_cover_both_bus_parities() {
    let children: Vec<ZkChild> = STEPS
        .iter()
        .map(|&steps| {
            let (program, _, pi, proof) = zk_child(1, steps);
            ZkChild::announced(&program, &pi, &proof).unwrap()
        })
        .collect();
    let depths: Vec<usize> = children.iter().map(bus_depth).collect();
    let stacks: Vec<usize> = children.iter().map(|c| c.zk_stack().unwrap().0.stack_log).collect();
    assert_eq!(depths, [18, 17]);
    assert_eq!(stacks, [20, 19]);
}

/// The zk leaf's rows are the native verifier's, row for row: the guest's, read from the leaf's memory, against the
/// guest-shaped model's and the record's, on the small program at 1/16 in both test shapes ([`STEPS`]); TzEL's
/// `zk_leaf_programs` runs the same on each of TzEL's programs.
#[test]
fn the_zk_leafs_rows_are_the_records() {
    StableProver::init();
    for steps in STEPS {
        let (program, _, pi, proof) = zk_child(1, steps);
        let ok = shapes(vec![ZkChild::announced(&program, &pi, &proof).unwrap()]);
        let report = check::rows_agree::<StableProver>(&program, &pi, &proof, &ok).expect("the rows agree");
        eprintln!("{steps} steps: {report:?}");
        assert!(report.rows > report.ring_rows);
    }
}

/// The leaf verifies zk children of the small program with `verify_sub_zk`, and its cycles per child.
/// In both test shapes ([`STEPS`]), with no unconstrained read ([`run`]).
#[test]
fn the_zk_leaf_verifies_zk_children() {
    StableProver::init();
    for steps in STEPS {
        let (program, _, pi1, p1) = zk_child(1, steps);
        let (_, _, pi2, p2) = zk_child(2, steps);
        let ok = shapes(vec![ZkChild::announced(&program, &pi1, &p1).unwrap()]);
        assert_eq!(
            ZkChild::announced(&program, &pi2, &p2).unwrap(),
            ok.children[0],
            "one shape, whatever the witness"
        );
        let one = run(&program, &[(pi1, p1.clone())], &ok, &ok, |_| ()).expect("the leaf accepts one child");
        let two = run(&program, &[(pi1, p1), (pi2, p2)], &ok, &ok, |_| ()).expect("the leaf accepts two children");
        eprintln!(
            "zk children of a small program of {steps} steps at 1/16: leaf of 1 {one} cycles, of 2 {two}, per child {}",
            two - one
        );
    }
}

/// How a tamper test forges a cell: adds to it, or multiplies it (a count, `g^n`, by `g` or `g^-1`: off by one).
#[derive(Clone, Copy, Debug)]
enum Tamper {
    Add(F192),
    Mul(F192),
}

/// The streams whose cells, or which of their cells, are counts, `g^n` (`cells::count`): the entry, the aux pointer, the
/// counts' groupings and chunks, the tables' logs, the opening's distinct positions, slots and repeats, the block
/// groups' order. Adding one to a count leaves the exponent's range, which a range check refuses before anything
/// reads it; a count off by one is the forgery a consistency check must catch.
fn is_count(name: &str, at: usize) -> bool {
    match name {
        "zk_child_meta" => at < 2,
        "zk_aux_groups" | "zk_fold_blocks" | "zk_phi_chunks" | "table_logs" | "zc_tau_max" | "merkle_distinct"
        | "merkle_slots" | "merkle_repeats" | "block_group_order" => true,
        _ => false,
    }
}

/// The Merkle caps' cells no check reads, for level `e`'s `flags` (`merkle_cap_active`, honest), as
/// `verify_merkle_cap` and the walk read them: a node is hashed iff it is the root or flagged; an unhashed node pins
/// its children's flags to zero; a query pins its cap leaf's flag to one; a hashed node pins its children's digests.
/// So a digest is free at node 0 and under an unhashed parent, and a flag at cells 0 and 1 (node 0's, and the root's,
/// which is always hashed) and at a cap leaf no query reaches under a hashed parent. Each other cell, changed by one
/// (a flag toggled: the field has characteristic 2), is refused.
fn free_cap_cell(name: &str, flags: &[F192], at: usize) -> bool {
    let leaves = flags.len() / 2;
    let hashed = |node: usize| node == 1 || (node < leaves && flags[node] != F192::ZERO);
    match name {
        "merkle_caps" => {
            let node = at / 2;
            node == 0 || (node >= 2 && !hashed(node / 2))
        }
        "merkle_cap_active" => at < 2 || (at >= leaves && flags[at] == F192::ZERO && hashed(at / 2)),
        _ => false,
    }
}

/// The leaf refuses a wrong deferred value `v*`, a wrong entry, and every tampered hint the child's verification
/// reads: each proof scalar (each of its three limbs), each linear part's seed, each hint of the shape, the ring
/// switch's roots, the counts' groupings and the opening's Merkle witness; each count also off by one either way
/// ([`is_count`]). Every `STRIDE`-th cell of a long stream. The Merkle caps and their flags hold cells no check reads
/// (`free_cap_cell`): the leaf must accept a tamper there, and refuse it everywhere else.
fn refuses_tampered_hints(steps: usize) {
    StableProver::init();
    let (program, b1, pi1, p1) = zk_child(1, steps);
    let ok = shapes(vec![ZkChild::announced(&program, &pi1, &p1).unwrap()]);
    let children = [(pi1, p1.clone())];

    // Another entry: its key is not the announcement.
    let two_shapes = shapes(vec![
        ok.children[0],
        ZkChild {
            log_memory: 1,
            ..ok.children[0]
        },
    ]);
    assert!(run(&program, &children, &two_shapes, &two_shapes, |_| ()).is_ok());
    assert!(
        run(&program, &children, &two_shapes, &two_shapes, |h| {
            h.stream_mut("zk_child_meta")[0][0] = count(1)
        })
        .is_err()
    );
    tampered_hints_refused(&format!("{steps} steps"), &program, &b1, pi1, &p1, &ok);
}

/// [`refuses_tampered_hints`] on a zk proof `proof` of `program` on `pi` (`bytes`), in the leaf of `ok`, which admits
/// it: a wrong `v*`, each other entry of the program's size, and every tampered hint.
fn tampered_hints_refused(label: &str, program: &Program, b1: &[u8; 32], pi1: [F192; 2], p1: &[u8], ok: &ZkShapes) {
    const STRIDE: usize = 7;
    let (program, b1, p1) = (program, *b1, p1.to_vec());
    let children = [(pi1, p1.clone())];

    // v*: the bus's bytecode row fails.
    assert!(
        run(program, &children, ok, ok, |h| h.stream_mut("zk_child_meta")[0][2] +=
            F192::ONE)
        .is_err(),
        "{label}: a wrong v*"
    );
    // Each other entry of the guest: its key is not the announcement.
    let own = ZkChild::announced(program, &pi1, &p1).unwrap();
    let baked = entries(kbc_of(program), ok);
    for (other, _) in baked.iter().enumerate().filter(|(_, entry)| **entry != own) {
        assert!(
            run(program, &children, ok, ok, |h| h.stream_mut("zk_child_meta")[0][0] =
                count(other))
            .is_err(),
            "{label}: entry {other}, not its own"
        );
    }

    // Which cells of each stream the child's verification reads: the proof's scalars and the seeds at their places,
    // the block groups' order but for the pull side's groups (upstream's `verify_tables` certifies the push and count
    // sides' only: pull's blocks mirror push's), every other stream whole.
    let map = zk_placeholder_map(kbc_of(program), ok);
    let pull_groups = ints(&map, "SIDE_GROUP_START")[1]..ints(&map, "SIDE_GROUP_START")[2];
    let (hints, layout) = verifier::zk::guest::hints_and_layout(program.bytecode(), &b1, &p1, None).unwrap();
    let summary = verifier::zk::guest::verify(program.bytecode(), &b1, &p1, None, &hints).unwrap();
    let scalars = summary.read.scalars.len();
    let seeds: Vec<usize> = layout.hidden.iter().copied().chain(layout.aux.clone()).collect();
    let (_, honest) = leaf_witness_zk::<StableProver>(program, [F192::ZERO; 2], &children, ok).unwrap();
    let (g, g_inv) = (count(1), F192::from(primitives::field::F64::G.inv()));
    assert_eq!(count(5) * g_inv, count(4));
    let mut cases: Vec<(String, usize, usize, Tamper)> = Vec::new();
    for (name, entries) in &honest.0 {
        if name.starts_with("tree_") {
            continue;
        }
        for (e, entry) in entries.iter().enumerate() {
            let cells: Vec<usize> = match name.as_str() {
                "stream" => (0..scalars).collect(),
                "zk_phi" => seeds.clone(),
                "block_group_order" => (0..entry.len()).filter(|i| !pull_groups.contains(i)).collect(),
                _ => (0..entry.len()).collect(),
            };
            // A short stream whole, a long one every STRIDE-th cell.
            let stride = if cells.len() <= 64 { 1 } else { STRIDE };
            for &at in cells.iter().step_by(stride) {
                cases.push((name.clone(), e, at, Tamper::Add(F192::ONE)));
                if name == "stream" {
                    cases.push((name.clone(), e, at, Tamper::Add(F192::new(0, 1, 0))));
                    cases.push((name.clone(), e, at, Tamper::Add(F192::new(0, 0, 1))));
                }
                if is_count(name, at) {
                    cases.push((name.clone(), e, at, Tamper::Mul(g)));
                    cases.push((name.clone(), e, at, Tamper::Mul(g_inv)));
                }
            }
        }
    }
    // The leaf, its statement and its honest witness, once; each case a forged copy of the witness, on 8 threads.
    let (leaf, _) = leaf_witness_zk::<StableProver>(program, [F192::ZERO; 2], &children, ok).unwrap();
    let guests = zk_guests(kbc_of(program), ok);
    let statement = leaf.statement(guests, crate::tree::zk_iv(program));
    let accepts = |hints: &Hints| execute(&guests.leaf, &hints.0, statement).is_ok();
    assert!(accepts(&honest));
    let accepted: Vec<bool> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..8)
            .map(|w| {
                let (cases, honest, accepts) = (&cases, &honest, &accepts);
                scope.spawn(move || {
                    let mut out = Vec::new();
                    for (name, e, at, tamper) in cases.iter().skip(w).step_by(8) {
                        let mut forged = Hints(honest.0.clone());
                        let cell = &mut forged.stream_mut(name)[*e][*at];
                        match *tamper {
                            Tamper::Add(delta) => *cell += delta,
                            Tamper::Mul(factor) => *cell *= factor,
                        }
                        out.push(accepts(&forged));
                    }
                    out
                })
            })
            .collect();
        let per_worker: Vec<Vec<bool>> = workers.into_iter().map(|w| w.join().unwrap()).collect();
        (0..cases.len()).map(|i| per_worker[i % 8][i / 8]).collect()
    });
    let honest_flags = |e: usize| &honest.0.iter().find(|(n, _)| n == "merkle_cap_active").unwrap().1[e];
    let mut by_stream: BTreeMap<&str, (usize, usize, usize)> = BTreeMap::new();
    let mut wrong = Vec::new();
    for ((name, e, at, tamper), &accepted) in cases.iter().zip(&accepted) {
        let cap = ["merkle_caps", "merkle_cap_active"].contains(&name.as_str());
        let free = cap && matches!(tamper, Tamper::Add(_)) && free_cap_cell(name, honest_flags(*e), *at);
        let (n, n_accepted, n_free) = by_stream.entry(name).or_default();
        *n += 1;
        *n_accepted += usize::from(accepted);
        *n_free += usize::from(free);
        if accepted != free {
            wrong.push(format!(
                "{name}[{e}][{at}] {tamper:?}: accepted {accepted}, free {free}"
            ));
        }
    }
    eprintln!("{label}: tampered cells by stream (tried, accepted, free): {by_stream:?}");
    assert!(
        by_stream.contains_key("merkle_caps") && by_stream.contains_key("merkle_distinct"),
        "{label}: the opening's witness is tampered"
    );
    assert!(
        wrong.is_empty(),
        "{label}: {} tampers accepted where a check reads the cell, or refused where none does:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

#[test]
fn the_zk_leaf_refuses_tampered_hints() {
    refuses_tampered_hints(STEPS[0]);
}

/// [`refuses_tampered_hints`] in the other test shape: an odd bus depth, a smaller stack.
#[test]
fn the_zk_leaf_refuses_tampered_hints_at_an_odd_bus_depth() {
    refuses_tampered_hints(STEPS[1]);
}

/// A zk child read from TzEL's fixtures: the public input's bytes and halves, and the proof.
pub(crate) type Fixture = ([u8; 32], [F192; 2], Vec<u8>);

/// TzEL's 11 programs and two zk proofs of each at 1/16, from the directory `TZEL_ZK_FIXTURES` (TzEL's
/// `circuit/examples/zk_agg_cost.rs`, `KIND=fixtures`): its guest `tzel.py`, compiled here per program, and per
/// program and witness `w` the public input's 32 bytes and the proof, `<kind>_<n>_<w>.{pi,proof}`. Each program is
/// padded to `2^TZEL_KBC` instructions, as TzEL compiles it, so that one mixed tree takes all of them.
pub(crate) fn tzel_fixtures() -> Vec<(String, Program, [Fixture; 2])> {
    let dir = std::path::PathBuf::from(
        std::env::var("TZEL_ZK_FIXTURES").expect("TZEL_ZK_FIXTURES, the directory of TzEL's zk proofs"),
    );
    let guest = std::fs::read_to_string(dir.join("tzel.py")).expect("the TzEL guest");
    let programs = [
        (3, 0),
        (1, 1),
        (1, 2),
        (1, 3),
        (1, 4),
        (1, 5),
        (2, 1),
        (2, 2),
        (2, 3),
        (2, 4),
        (2, 5),
    ];
    programs
        .into_iter()
        .map(|(kind, n): (u8, usize)| {
            let map = BTreeMap::from([
                ("KIND_PLACEHOLDER".to_string(), kind.to_string()),
                ("N_INPUTS".to_string(), n.to_string()),
            ]);
            let ast = zkdsl_compiler::parse_with_replacements(&guest, &map).expect("parse the TzEL guest");
            let program = Program::from(zkdsl_compiler::compile_padded(&ast, entries::TZEL_KBC));
            assert_eq!(
                kbc_of(&program),
                entries::TZEL_KBC,
                "a TzEL program fits 2^TZEL_KBC instructions"
            );
            let fixture = |w: usize| -> Fixture {
                let base = dir.join(format!("{kind}_{n}_{w}"));
                let bytes: [u8; 32] = std::fs::read(base.with_extension("pi")).expect("a public input")[..]
                    .try_into()
                    .expect("32 bytes");
                let limb = |i: usize| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap());
                let pi = [F192::new(limb(0), limb(1), 0), F192::new(limb(2), limb(3), 0)];
                (bytes, pi, std::fs::read(base.with_extension("proof")).expect("a proof"))
            };
            (format!("kind {kind}, {n} inputs"), program, [fixture(1), fixture(2)])
        })
        .collect()
}

/// TzEL's 11 shapes (`TZEL_CHILDREN`), each on real zk proofs of its program at 1/16 in the leaf of
/// `ZkShapes::TZEL`, as the tests above run the small program's: the proofs announce the program's entry, whatever
/// the witness; a leaf of 1 and of 2 children accepts with no unconstrained read; `check::entry_is_native`;
/// `check::rows_agree`; and [`tampered_hints_refused`] (a wrong `v*`, each other entry of the program's size, every
/// hint tampered, each count off by one either way, the free set exact).
///
/// Run it with TzEL's proofs: in TzEL, `KIND=fixtures DIR=<dir> cargo run --release -p tzel-circuit --example
/// zk_agg_cost`, then here `TZEL_ZK_FIXTURES=<dir> cargo test --release -p aggregation tzels_shapes --
/// --ignored --nocapture`.
#[test]
#[ignore = "slow, and needs TzEL's zk proofs (TZEL_ZK_FIXTURES)"]
fn tzels_shapes_pass_the_zk_leafs_tests() {
    StableProver::init();
    let tzel = ZkShapes::TZEL;
    let fixtures = tzel_fixtures();
    let mut found = Vec::new();
    for (label, program, [(b1, pi1, p1), (_, pi2, p2)]) in &fixtures {
        let label = label.as_str();
        let child = ZkChild::announced(program, pi1, p1).expect("a zk proof");
        assert_eq!(
            ZkChild::announced(program, pi2, p2).unwrap(),
            child,
            "{label}: one shape, whatever the witness"
        );
        assert!(TZEL_CHILDREN.contains(&child), "{label}: no entry for {child:?}");
        found.push(child);

        let one = run(program, &[(*pi1, p1.clone())], &tzel, &tzel, |_| ()).expect("the leaf accepts one child");
        let two = run(program, &[(*pi1, p1.clone()), (*pi2, p2.clone())], &tzel, &tzel, |_| ())
            .expect("the leaf accepts two children");
        let entry = check::entry_is_native(program, pi1, p1, &tzel).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert_eq!(entry, child, "{label}: the native stack's entry");
        let report =
            check::rows_agree::<StableProver>(program, pi1, p1, &tzel).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert!(report.rows > report.ring_rows);
        eprintln!(
            "{label}: leaf of 1 {one} cycles, of 2 {two}, per child {}; {report:?}",
            two - one
        );
        tampered_hints_refused(label, program, b1, *pi1, p1, &tzel);
    }
    found.sort_by_key(|c| (c.kbc, c.log_memory, c.table_rows));
    let mut baked = TZEL_CHILDREN.to_vec();
    baked.sort_by_key(|c| (c.kbc, c.log_memory, c.table_rows));
    assert_eq!(found, baked, "every entry is a program's");
}

/// A plain proof, and a zk proof at a rate no entry has, are refused.
#[test]
fn the_zk_leaf_refuses_a_plain_proof_and_another_rate() {
    StableProver::init();
    let (program, _, pi1, p1) = zk_child(1, 1024);
    let ok = shapes(vec![ZkChild::announced(&program, &pi1, &p1).unwrap()]);
    // A zk proof at rate 1/8: the host has no entry for it, and a leaf handed its stream under the 1/16 entry refuses
    // it.
    let (_, _, pi, eighth) = zk_proof(1, 1024, 3);
    assert_eq!(pi, pi1);
    assert!(leaf_witness_zk::<StableProver>(&program, [F192::ZERO; 2], &[(pi, eighth.clone())], &ok).is_err());
    let rate3 = shapes(vec![
        ok.children[0],
        ZkChild::announced(&program, &pi, &eighth).unwrap(),
    ]);
    assert!(
        run(&program, &[(pi1, eighth)], &rate3, &ok, |_| ()).is_err(),
        "rate 1/8 is admitted"
    );
    // A plain proof's stream in place of the zk proof's.
    let (w, _) = test_witness(1);
    let scalars = vec![("secret".to_string(), vec![w.iter().map(to_scalar).collect()])];
    let (plain, _) = StableProver::prove(&program, &scalars, pi1.map(|x| to_scalar(&x)), 4).unwrap();
    let stream = front_stream(&plain);
    assert!(
        run(&program, &[(pi1, p1)], &ok, &ok, move |h| h.stream_mut("stream")[0] =
            stream)
        .is_err(),
        "a plain proof is admitted"
    );
}

/// The upstream guest functions `zk_child.py` mirrors over pairs, each with the hash of its source when its mirror was
/// last checked against it. The weekly rebase fails here when upstream changes one: re-check the mirror, then update
/// the hash.
///
/// Re-pinned on the move to F192 (upstream #1160), each mirror re-checked against its upstream function:
/// - `level0_row`, `level0_rows`, `opening_first`, `opening_queries`: the lane fold `alpha + beta x` became a dot
///   product with the level's eq table (`level0_fold`); the mirrors take `eqw` and call `level0_fold` with no zero lane.
/// - `level_queries`: builds that eq table from the alphas, no high part; `level_queries_zk` does the same.
/// - `level_residual`: no high part; `level_residual_zk` sums padfold's weights alone, `M = W_kappa(x) + W_kappa(s)`.
/// - `open_stacked`: plain rounds, the roots' halves read as cells, no OOD grind, `challenge_lanes`; the mirror adds
///   level 0's padfold message before the next root.
/// - `gkr_round`, `gkr_layers`, `gkr_last_layers`, `gkr_layer`, `verify_bus_gkr`, `sumcheck_round4`,
///   `keccak_plain_rounds`: every grind is gone, and with it the `tabs` and `g_bus_mu` arguments.
/// - `plain_round` replaces `opening_tail_round`.
/// - `verify_tables`: no grind, `plain_round`, and the public input's third line (the top limbs', zero).
/// - `keccak_layer`: no grind, and the layer's point is `(s^2 + s + KECCAK_POINT_OFFSET) / y` (newly pinned).
/// - `verify_keccak`: no grind; the permutation taking the last slices draws the ring map's first challenge.
/// - `verify_sub`: the root's halves as cells, the OOD value then the first weight with no grind, no bus grind, the
///   ring map's first challenge from `verify_keccak`, three public-input lines.
///
/// Unchanged: `level0_leaf`, `level_rate`, `gkr_children`, `gkr_product_check`.
///
/// Added after the port: `keccak_claims_zk` (`keccak_claims` over pairs: the same challenges, weights and quarters,
/// each sum kept as a `c` and an `l`).
const MIRRORED: [(&str, &str, &str); 24] = [
    ("level0_leaf_zk", "level0_leaf", "37cfbdfc1deb5c90"),
    ("level0_row_zk", "level0_row", "ef97e637bbd8996e"),
    ("level0_rows_zk", "level0_rows", "0db9e1acd182837b"),
    ("opening_first_zk", "opening_first", "b8d9ebd6bf6dbc91"),
    ("opening_queries_zk", "opening_queries", "fd47f92dff13d3b5"),
    ("level_queries_zk", "level_queries", "98538e20407dfec1"),
    ("level_residual_zk", "level_residual", "dadcea24601e0d1c"),
    ("zk_level_rate", "level_rate", "ab50ef557210807c"),
    ("open_stacked_zk", "open_stacked", "e1a7d1c2bf8ac121"),
    ("gkr_children_zk", "gkr_children", "e788a5cb77160bc4"),
    ("gkr_product_check_zk", "gkr_product_check", "152f4e98fc5389ff"),
    ("gkr_round_zk", "gkr_round", "72a30aabe24956c2"),
    ("gkr_layers_zk", "gkr_layers", "dbf8d5f757a2ac9e"),
    ("gkr_last_layers_zk", "gkr_last_layers", "ac214391fd476a2d"),
    ("gkr_layer_zk", "gkr_layer", "cdd88b1505eda1cb"),
    ("verify_bus_gkr_zk", "verify_bus_gkr", "e6a476c6c815e024"),
    ("plain_round_zk", "plain_round", "307db803ea48eb02"),
    ("sumcheck_round4_zk", "sumcheck_round4", "9c4aa4c2931df37e"),
    ("verify_tables_zk", "verify_tables", "d9a18f3f08a10ae4"),
    ("keccak_layer_zk", "keccak_layer", "83b3b4305a37eb1d"),
    ("keccak_plain_rounds_zk", "keccak_plain_rounds", "b55069a37f788624"),
    ("verify_keccak_zk", "verify_keccak", "87594d4083a1cac5"),
    ("verify_sub_zk", "verify_sub", "0c0c64b9299f1a19"),
    ("keccak_claims_zk", "keccak_claims", "49650200ab706582"),
];

/// A top-level function's source in a zkDSL file: from `def name(` to the next top-level definition.
fn function_source<'a>(source: &'a str, name: &str) -> &'a str {
    let start = source
        .find(&format!("\ndef {name}("))
        .unwrap_or_else(|| panic!("no function {name}"))
        + 1;
    let end = ["\ndef ", "\n@"]
        .iter()
        .filter_map(|next| source[start..].find(next))
        .min()
        .map_or(source.len(), |at| start + at + 1);
    &source[start..end]
}

/// No upstream function `zk_child.py` mirrors has changed since its mirror was checked against it.
#[test]
fn the_mirrored_upstream_functions_are_unchanged() {
    let mut changed = Vec::new();
    for (mirror, upstream, pinned) in MIRRORED {
        function_source(ZK_CHILD, mirror);
        let hash = keccak256::hash(function_source(crate::guest::GUEST_SOURCE, upstream).as_bytes());
        let hash: String = hash[..8].iter().map(|b| format!("{b:02x}")).collect();
        if hash != pinned {
            changed.push(format!("(\"{mirror}\", \"{upstream}\", \"{hash}\")"));
        }
    }
    assert!(
        changed.is_empty(),
        "upstream changed the functions these mirror; re-check each mirror, then pin:\n{}",
        changed.join(",\n")
    );
}

/// The native zk-mode verifier's sources: `verify_sub_zk`'s real reference, which `zk_child.py` follows step for step
/// (`doc/zk-aggregation.md`), and the rows of which the outer Spartan proves.
const NATIVE_SOURCES: [(&str, &str); 5] = [
    (
        "zk/outer.rs",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../verifier/src/zk/outer.rs")),
    ),
    (
        "zk/spartan.rs",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../verifier/src/zk/spartan.rs")),
    ),
    (
        "zk/mod.rs",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../verifier/src/zk/mod.rs")),
    ),
    (
        "lib.rs",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../verifier/src/lib.rs")),
    ),
    (
        "whir.rs",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../verifier/src/whir.rs")),
    ),
];

/// The native verifier's functions and constants `zk_child.py` follows, each with the hash of its source when the
/// guest was last checked against it, as [`MIRRORED`] pins upstream's guest functions. A change to one fails
/// `the_native_zk_reference_is_unchanged`, naming it: re-check the guest's part that follows it (and the baked tables,
/// `zk_child::tables`), then update the hash.
///
/// `walk_core` and `verify_whir` are pinned whole: their zk branches (the counts and the zk stack, the hidden
/// section; level 0's salt and padfold) are spread through them.
const NATIVE_REFERENCE: [(&str, &str, &str); 13] = [
    ("zk/outer.rs", "verify_with", "a132fd5fd1e3e0d7"),
    ("zk/outer.rs", "verify_keys", "24b77db0eccfa35b"),
    ("zk/outer.rs", "opening_keys", "87de5cddeedaa4b3"),
    ("zk/outer.rs", "entry_weight", "c407415ee9e0df59"),
    ("zk/outer.rs", "read_counts", "e27d47c3cffb0da3"),
    ("zk/spartan.rs", "verify", "6e7156c8ebb778a7"),
    ("zk/mod.rs", "SALT_WORDS", "670cac585f2a8839"),
    ("lib.rs", "verify_zk_opening", "d4ff889cbe4b6f78"),
    ("lib.rs", "walk_core", "6fac62b659cd2fc3"),
    ("whir.rs", "verify_whir", "514e7c2cd3a32013"),
    ("whir.rs", "zk_padding_factor", "bb8c612d55e0ca10"),
    ("whir.rs", "ZK_PADDING_EXTRA", "5cadab30b9b94727"),
    ("whir.rs", "derive_zk_config", "ec51cd289c2df3fc"),
];

/// A Rust item's source: a constant's line, or a function's text from its `fn` line to the brace that closes it, at
/// the indentation the `fn` line has. Exactly one item of that name in the file.
fn rust_item_source<'a>(source: &'a str, file: &str, name: &str) -> &'a str {
    let lines: Vec<(usize, &str)> = source
        .split_inclusive('\n')
        .scan(0, |at, line| {
            let start = *at;
            *at += line.len();
            Some((start, line))
        })
        .collect();
    let is_item = |line: &str| {
        let words: Vec<&str> = line.split(|c: char| !(c.is_alphanumeric() || c == '_')).collect();
        words
            .windows(2)
            .any(|w| (w[0] == "fn" || w[0] == "const") && w[1] == name)
            && !line.trim_start().starts_with("//")
    };
    let found: Vec<usize> = (0..lines.len()).filter(|&i| is_item(lines[i].1)).collect();
    let [first] = found[..] else {
        panic!("{file}: {} items named {name}", found.len());
    };
    let (start, line) = lines[first];
    if line.contains(" const ") || line.trim_start().starts_with("const ") {
        return &source[start..start + line.len()];
    }
    let indent = &line[..line.len() - line.trim_start().len()];
    let close = format!("{indent}}}\n");
    let end = lines[first..]
        .iter()
        .find(|(_, l)| *l == close)
        .unwrap_or_else(|| panic!("{file}: {name} does not close"));
    &source[start..end.0 + end.1.len()]
}

/// No part of the native zk-mode verifier `zk_child.py` follows has changed since the guest was checked against it.
#[test]
fn the_native_zk_reference_is_unchanged() {
    let mut changed = Vec::new();
    for (file, name, pinned) in NATIVE_REFERENCE {
        let source = NATIVE_SOURCES.iter().find(|(f, _)| *f == file).unwrap().1;
        let hash = keccak256::hash(rust_item_source(source, file, name).as_bytes());
        let hash: String = hash[..8].iter().map(|b| format!("{b:02x}")).collect();
        if hash != pinned {
            changed.push(format!("(\"{file}\", \"{name}\", \"{hash}\")"));
        }
    }
    assert!(
        changed.is_empty(),
        "the native zk-mode verifier changed where zk_child.py follows it; re-check the guest against each, then pin:\n{}",
        changed.join(",\n")
    );
}

/// A zkDSL text's identifiers, each with whether a call's `(` follows it.
fn identifiers(text: &str) -> Vec<(&str, bool)> {
    let bytes = text.as_bytes();
    let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if word(bytes[i]) && (i == 0 || !word(bytes[i - 1])) {
            let start = i;
            while i < bytes.len() && word(bytes[i]) {
                i += 1;
            }
            let call = bytes[i..].iter().find(|b| **b != b' ') == Some(&b'(');
            if !bytes[start].is_ascii_digit() {
                out.push((&text[start..i], call));
            }
        } else {
            i += 1;
        }
    }
    out
}

/// The hidden section reaches no grind (`doc/zk-aggregation.md`, L1): at F192 only the WHIR queries grind, so no
/// grinding constant and no nonce absorb is reachable from it, and its words are all hidden scalars, one run, which
/// the hidden count (`h_end == h0 * hidden_g`) and the linear parts' check (`zk_check_phis`) take it to be. The section
/// is `verify_sub_zk`'s text from its hidden section's start to the hidden count's check, closed under the functions it
/// calls (in the zk guest's whole source, upstream's library included) and the constants it names.
#[test]
fn the_hidden_section_has_no_grind() {
    let source = zk_guest_source("");
    let main = function_source(&source, "verify_sub_zk");
    let start = main.find("# ---- the hidden section").expect("the hidden section");
    let end = main.find("h_end = cursor").expect("the hidden count");
    let mut pending = vec![&main[start..end]];
    let (mut seen, mut grinds) = (std::collections::BTreeSet::new(), std::collections::BTreeSet::new());
    while let Some(text) = pending.pop() {
        for (name, call) in identifiers(text) {
            if !seen.insert(name) {
                continue;
            }
            let upper = name
                .bytes()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_');
            if (name.contains("GRIND") && upper && !name.ends_with("_PLACEHOLDER"))
                || ["grind_check", "fs_absorb_nonce", "opening_message", "challenge_lanes"].contains(&name)
            {
                grinds.insert(name);
            }
            if call && source.contains(&format!("\ndef {name}(")) {
                pending.push(function_source(&source, name));
            } else if let Some(at) = source.find(&format!("\n{name} = ")) {
                // A constant: what it is defined from.
                let line = &source[at + 1..];
                pending.push(&line[..line.find('\n').unwrap_or(line.len())]);
            }
        }
    }
    assert!(seen.contains("eqtree_frame"), "the walk reaches upstream's functions");
    assert!(
        seen.contains("verify_keccak_zk"),
        "the walk reaches the Keccak reduction"
    );
    assert!(grinds.is_empty(), "the hidden section's grinds: {grinds:?}");
    // And the walk would see one: the opening's query grind, from the whole child.
    let mut whole = std::collections::BTreeSet::new();
    let mut pending = vec![main];
    while let Some(text) = pending.pop() {
        for (name, call) in identifiers(text) {
            if whole.insert(name) && call && source.contains(&format!("\ndef {name}(")) {
                pending.push(function_source(&source, name));
            }
        }
    }
    assert!(whole.contains("grind_check") && whole.contains("QUERY_GRIND_BITS"));
}
