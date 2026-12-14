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
    for kbc in [14, 15] {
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

/// Every baked entry is the native verifier's zk stack for its shape: TzEL's, at each program size.
#[test]
fn the_baked_lane_maps_are_the_native_zk_stacks() {
    for kbc in [14, 15] {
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
#[test]
fn the_baked_entry_is_the_native_verifiers_stack() {
    let (program, _, pi, proof) = zk_child(1, 1024);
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
}

/// The zk leaf's rows are the native verifier's, row for row: the guest's, read from the leaf's memory, against the
/// guest-shaped model's and the record's, on the small program at 1/16 (TzEL's `zk_leaf_programs` runs the same on
/// each of TzEL's programs).
#[test]
fn the_zk_leafs_rows_are_the_records() {
    StableProver::init();
    let (program, _, pi, proof) = zk_child(1, 1024);
    let ok = shapes(vec![ZkChild::announced(&program, &pi, &proof).unwrap()]);
    let report = check::rows_agree::<StableProver>(&program, &pi, &proof, &ok).expect("the rows agree");
    eprintln!("{report:?}");
    assert!(report.rows > report.ring_rows);
}

/// The leaf verifies zk children of the small program with `verify_sub_zk`, and its cycles per child.
#[test]
fn the_zk_leaf_verifies_zk_children() {
    StableProver::init();
    let (program, _, pi1, p1) = zk_child(1, 1024);
    let (_, _, pi2, p2) = zk_child(2, 1024);
    let ok = shapes(vec![ZkChild::announced(&program, &pi1, &p1).unwrap()]);
    assert_eq!(
        ZkChild::announced(&program, &pi2, &p2).unwrap(),
        ok.children[0],
        "one shape, whatever the witness"
    );
    let one = run(&program, &[(pi1, p1.clone())], &ok, &ok, |_| ()).expect("the leaf accepts one child");
    let two = run(&program, &[(pi1, p1), (pi2, p2)], &ok, &ok, |_| ()).expect("the leaf accepts two children");
    eprintln!(
        "zk children of a small program at 1/16: leaf of 1 {one} cycles, of 2 {two}, per child {}",
        two - one
    );
}

/// The leaf refuses a wrong deferred value `v*`, a wrong entry, and every tampered hint the child's verification
/// reads: each proof scalar (each of its three limbs), each linear part's seed, each hint of the shape, the ring switch's roots,
/// the counts' groupings and the opening's Merkle witness. Every `STRIDE`-th cell of a long stream; the Merkle caps and
/// their flags hold cells no path reads (`child::merkle_hints`), which may change freely.
#[test]
fn the_zk_leaf_refuses_tampered_hints() {
    const STRIDE: usize = 7;
    StableProver::init();
    let (program, b1, pi1, p1) = zk_child(1, 1024);
    let ok = shapes(vec![ZkChild::announced(&program, &pi1, &p1).unwrap()]);
    let children = [(pi1, p1.clone())];

    // v*: the bus's bytecode row fails.
    assert!(
        run(&program, &children, &ok, &ok, |h| h.stream_mut("zk_child_meta")[0]
            [2] += F192::ONE)
        .is_err(),
        "a wrong v*"
    );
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

    // Which cells of each stream the child's verification reads: the proof's scalars and the seeds at their places,
    // the block groups' order but for the pull side's groups (upstream's `verify_tables` certifies the push and count
    // sides' only: pull's blocks mirror push's), every other stream whole.
    let map = zk_placeholder_map(kbc_of(&program), &ok);
    let pull_groups = ints(&map, "SIDE_GROUP_START")[1]..ints(&map, "SIDE_GROUP_START")[2];
    let (hints, layout) = verifier::zk::guest::hints_and_layout(program.bytecode(), &b1, &p1, None).unwrap();
    let summary = verifier::zk::guest::verify(program.bytecode(), &b1, &p1, None, &hints).unwrap();
    let scalars = summary.read.scalars.len();
    let seeds: Vec<usize> = layout.hidden.iter().copied().chain(layout.aux.clone()).collect();
    let (_, honest) = leaf_witness_zk::<StableProver>(&program, [F192::ZERO; 2], &children, &ok).unwrap();
    let mut cases: Vec<(String, usize, usize, F192)> = Vec::new();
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
                cases.push((name.clone(), e, at, F192::ONE));
                if name == "stream" {
                    cases.push((name.clone(), e, at, F192::new(0, 1, 0)));
                    cases.push((name.clone(), e, at, F192::new(0, 0, 1)));
                }
            }
        }
    }
    // The leaf, its statement and its honest witness, once; each case a forged copy of the witness, on 8 threads.
    let (leaf, _) = leaf_witness_zk::<StableProver>(&program, [F192::ZERO; 2], &children, &ok).unwrap();
    let guests = zk_guests(kbc_of(&program), &ok);
    let statement = leaf.statement(guests, crate::tree::zk_iv(&program));
    let accepts = |hints: &Hints| execute(&guests.leaf, &hints.0, statement).is_ok();
    assert!(accepts(&honest));
    let accepted: Vec<bool> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..8)
            .map(|w| {
                let (cases, honest, accepts) = (&cases, &honest, &accepts);
                scope.spawn(move || {
                    let mut out = Vec::new();
                    for (name, e, at, delta) in cases.iter().skip(w).step_by(8) {
                        let mut forged = Hints(honest.0.clone());
                        forged.stream_mut(name)[*e][*at] += *delta;
                        out.push(accepts(&forged));
                    }
                    out
                })
            })
            .collect();
        let per_worker: Vec<Vec<bool>> = workers.into_iter().map(|w| w.join().unwrap()).collect();
        (0..cases.len()).map(|i| per_worker[i % 8][i / 8]).collect()
    });
    let mut by_stream: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
    for ((name, ..), accepted) in cases.iter().zip(&accepted) {
        let (n, ok) = by_stream.entry(name).or_default();
        *n += 1;
        *ok += usize::from(*accepted);
    }
    eprintln!("tampered cells by stream (tried, accepted): {by_stream:?}");
    for (name, (tried, accepted)) in &by_stream {
        let free = ["merkle_caps", "merkle_cap_active"].contains(name);
        assert!(free || *accepted == 0, "{name}: {accepted} of {tried} tampers accepted");
        assert!(*accepted < *tried, "{name}: every tamper accepted");
    }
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
const MIRRORED: [(&str, &str, &str); 23] = [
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
