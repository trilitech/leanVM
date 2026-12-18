use super::*;
use crate::zk_child::ZkChild;
use crate::zk_child::tests::{shapes, zk_child};
use lean_vm_core::StableProver;
use lean_vm_core::cpu::execute;

/// The steps of the three test programs, A, B and C: three bytecodes of one size, three zk shapes (stacks of `2^20`,
/// `2^19` and `2^20` words).
const STEPS: [usize; 3] = [1024, 512, 768];

/// The three programs, and per program the zk children of `seeds` (public input, proof).
type Txs = Vec<([F192; 2], Vec<u8>)>;

fn programs(seeds: &[u64]) -> (Vec<Program>, Vec<Txs>) {
    let mut programs = vec![];
    let mut txs = vec![];
    for steps in STEPS {
        let mut of_program = vec![];
        for &seed in seeds {
            let (program, _, pi, proof) = zk_child(seed, steps);
            if programs.len() == txs.len() {
                programs.push(program);
            }
            of_program.push((pi, proof));
        }
        txs.push(of_program);
    }
    (programs, txs)
}

/// The shapes admitting each program's children.
fn admitted(programs: &[Program], txs: &[Txs]) -> ZkShapes {
    let mut children: Vec<ZkChild> = programs
        .iter()
        .zip(txs)
        .map(|(program, txs)| ZkChild::announced(program, &txs[0].0, &txs[0].1).unwrap())
        .collect();
    children.dedup();
    shapes(children)
}

/// A mixed leaf's run on `table`'s witness over `children`, forged, its statement under the digest `digest`: `Err` if
/// the guest refuses.
fn run_forged(
    table: &ProgramTable,
    digest: [F192; 2],
    children: &[MixedChild],
    shapes: &ZkShapes,
    forge: impl FnOnce(&mut Hints),
) -> Result<usize, String> {
    let (leaf, mut hints) =
        leaf_witness_mixed::<StableProver>(table, [F192::ZERO; 2], children, shapes).map_err(|e| format!("{e:?}"))?;
    forge(&mut hints);
    let guests = table.guests(shapes);
    let execution = execute(&guests.leaf, &hints.0, leaf.statement(guests, digest)).map_err(|e| e.to_string())?;
    assert!(
        execution.unconstrained_reads.is_empty(),
        "the leaf reads unwritten cells"
    );
    Ok(execution.cycles)
}

/// The table refuses no program, programs of two sizes and a program twice.
#[test]
fn a_table_is_of_distinct_programs_of_one_size() {
    let (a, b) = (
        crate::tree::tests::test_program(1024),
        crate::tree::tests::test_program(512),
    );
    assert!(ProgramTable::new(&[]).is_err());
    assert!(ProgramTable::new(&[&a, &a]).is_err());
    assert_eq!(kbc_of(&a), kbc_of(&b));
    let table = ProgramTable::new(&[&a, &b]).unwrap();
    assert_eq!(table.slot(&b), Some(1));
    assert_ne!(table.digest(), ProgramTable::new(&[&b, &a]).unwrap().digest());
    let big = Program::from(zkdsl_compiler::compile_padded(
        &zkdsl_compiler::parse_with_replacements(
            crate::tree::tests::SOURCE,
            &BTreeMap::from([("STEPS_PLACEHOLDER".to_string(), "4".to_string())]),
        )
        .unwrap(),
        kbc_of(&a) + 1,
    ));
    assert!(ProgramTable::new(&[&a, &big]).is_err(), "two sizes");
}

/// A mixed tree of seven zk transactions of three programs, interleaved: leaves `[A, B, C]`, `[B, A]`, `[C]` and
/// `[A]`, two nodes over leaves and a root over nodes. Each verifies over its members; none on another order (across
/// programs), a member relabelled to another program, another table, a foreign claim on fewer or more variables, or a
/// wrong deferred value, nor with any one program's bytecode evaluated as another's. The guests refuse a child under
/// an unused slot or a non-boolean slot bit, a child under another program's slot, and a node joining a leaf of
/// another table.
#[test]
fn a_mixed_tree_aggregates() {
    StableProver::init();
    let (programs, txs) = programs(&[1, 2]);
    let ok = admitted(&programs, &txs);
    let refs: Vec<&Program> = programs.iter().collect();
    let table = ProgramTable::new(&refs).unwrap();
    let guests = table.guests(&ok);
    eprintln!(
        "mixed tree guests: 2^{} instructions (leaf code {}, node code {})",
        guests.log_size,
        guests.leaf.code_len(),
        guests.node.code_len()
    );
    let tx = |slot: usize, seed: usize| -> MixedChild { (slot, txs[slot][seed].0, txs[slot][seed].1.clone()) };
    let groups: [Vec<MixedChild>; 4] = [
        vec![tx(0, 0), tx(1, 0), tx(2, 0)],
        vec![tx(1, 1), tx(0, 1)],
        vec![tx(2, 1)],
        vec![tx(0, 0)],
    ];
    let members: Vec<Member> = groups.iter().flatten().map(|(slot, pi, _)| (*slot, *pi)).collect();

    let mut h = [F192::ZERO; 2];
    let mut leaves = vec![];
    for group in &groups {
        let (leaf, stats) = prove_leaf_mixed::<StableProver>(&table, h, group, 1, &ok).expect("a mixed leaf");
        eprintln!("mixed leaf of {}: {} cycles", group.len(), stats.cycles);
        h = leaf.h_out;
        leaves.push(leaf);
    }
    let first: Vec<Member> = members[..3].to_vec();
    assert!(leaves[0].verify_mixed(&table, &first, &ok), "a leaf of three programs");
    let mut swapped = first.clone();
    swapped.swap(0, 1);
    assert!(
        !leaves[0].verify_mixed(&table, &swapped, &ok),
        "a leaf's members reordered"
    );

    let (left, stats) = prove_node_mixed::<StableProver>(&table, &leaves[..2], 1, &ok).expect("a node over leaves");
    eprintln!("node over 2 mixed leaves: {} cycles", stats.cycles);
    let (right, _) = prove_node_mixed::<StableProver>(&table, &leaves[2..], 1, &ok).expect("a node over leaves");
    assert!(left.verify_mixed(&table, &members[..5], &ok), "a two-level mixed tree");
    let (root, stats) =
        prove_node_mixed::<StableProver>(&table, &[left.clone(), right.clone()], 1, &ok).expect("a root");
    eprintln!(
        "node over 2 mixed nodes: {} cycles, {} bytes",
        stats.cycles,
        root.size()
    );
    assert!(root.verify_mixed(&table, &members, &ok), "a three-level mixed tree");

    // The members' order across programs, and each member's program. Every program's children of one seed share
    // their public input, so swapping members 0 and 1 (A and B on the same input) moves programs alone.
    assert_eq!(members[0].1, members[1].1);
    for (i, j) in [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6)] {
        let mut other = members.clone();
        other.swap(i, j);
        assert_ne!(other, members);
        assert!(!root.verify_mixed(&table, &other, &ok), "members {i} and {j} swapped");
    }
    for i in 0..members.len() {
        for slot in 0..MIXED_PROGRAMS {
            if slot != members[i].0 {
                let mut other = members.clone();
                other[i].0 = slot;
                assert!(!root.verify_mixed(&table, &other, &ok), "member {i} relabelled {slot}");
            }
        }
    }
    assert!(!root.verify_mixed(&table, &members[..6], &ok), "fewer members");
    let mut more = members.clone();
    more.push(members[0]);
    assert!(!root.verify_mixed(&table, &more, &ok), "more members");
    let mut other = members.clone();
    other[3].1[0] += F192::ONE;
    assert!(!root.verify_mixed(&table, &other, &ok), "another public input");

    // Another table: the programs in another order, one dropped, one added (D, of A's size and shape).
    let (d, _) = program_d(&[]);
    for programs in [
        vec![refs[1], refs[0], refs[2]],
        vec![refs[0], refs[1]],
        vec![refs[0], refs[1], refs[2], &d],
    ] {
        let other = ProgramTable::new(&programs).unwrap();
        assert!(!root.verify_mixed(&other, &members, &ok), "another table");
    }
    // A plain or one-program root's verification.
    assert!(!root.verify_zk(&programs[0], &[], &ok));

    // The root's claims: each value, and the foreign claim's program coordinates dropped or one added.
    for i in 0..3 {
        let mut lie = root.clone();
        let [leaf, node] = lie.bytecodes.as_mut().unwrap();
        [&mut lie.foreign, leaf, node][i].value += F192::ONE;
        assert!(
            !lie.verify_mixed(&table, &members, &ok),
            "a wrong deferred value, claim {i}"
        );
    }
    let mut lie = root.clone();
    lie.foreign.point.drain(..MIXED_PROG_BITS);
    assert!(!lie.verify_mixed(&table, &members, &ok), "no program coordinates");
    let mut lie = root.clone();
    lie.foreign.point.insert(0, F192::ZERO);
    assert!(!lie.verify_mixed(&table, &members, &ok), "a program coordinate more");
    // Each program's bytecode enters the root's check: the table's IVs and digest kept, one slot's bytecode evaluated
    // as another program's, used slots and an unused one, is refused by the claim's evaluation alone.
    for slot in 0..=programs.len() {
        let mut evaluated = refs.clone();
        if slot < programs.len() {
            evaluated[slot] = &d;
        } else {
            evaluated.push(&d);
        }
        let doctored = ProgramTable {
            programs: evaluated,
            ..ProgramTable::new(&refs).unwrap()
        };
        assert!(
            doctored.chain([F192::ZERO; 2], &members) == table.chain([F192::ZERO; 2], &members)
                && doctored.digest == table.digest,
            "the statement is unchanged"
        );
        assert!(
            !doctored.holds(&root.foreign),
            "slot {slot} evaluated as another program"
        );
    }
    assert!(table.holds(&root.foreign));

    // The host refuses a slot the table does not fill and a node joining a leaf of another table; the guest refuses
    // a child under an unused slot, a non-boolean bit, a child under another program's slot, and a node over a leaf
    // of another table.
    assert!(
        prove_leaf_mixed::<StableProver>(
            &table,
            [F192::ZERO; 2],
            &[(3, txs[0][0].0, txs[0][0].1.clone())],
            1,
            &ok
        )
        .is_err()
    );
    let one = [tx(1, 0)];
    assert!(run_forged(&table, table.digest, &one, &ok, |_| ()).is_ok());
    let bit = |slot: usize, k: usize| -> F192 { if slot >> k & 1 == 1 { F192::ONE } else { F192::ZERO } };
    for slot in [0, 2, 3, MIXED_PROGRAMS - 1] {
        let refused = run_forged(&table, table.digest, &one, &ok, |h| {
            let entry = h.entry_mut("tree_mixed_child", 0);
            for k in 0..MIXED_PROG_BITS {
                entry[2 + k] = bit(slot, k);
            }
        });
        assert!(refused.is_err(), "a child of program 1 under slot {slot}");
    }
    for k in 0..MIXED_PROG_BITS {
        let refused = run_forged(&table, table.digest, &one, &ok, |h| {
            h.entry_mut("tree_mixed_child", 0)[2 + k] += F192::new(2, 0, 0);
        });
        assert!(refused.is_err(), "a non-boolean bit {k}");
    }
    // A table with an unused slot filled: the guest hashes the table it is given, which is then not the statement's.
    let refused = run_forged(&table, table.digest, &one, &ok, |h| {
        h.entry_mut("tree_programs", 0)[2 * 3] = F192::ONE;
    });
    assert!(refused.is_err(), "another table in the leaf");

    // A program D the table does not hold, of A's shape: a table T' = [A, B, C, D] admits it. A leaf under T' of an A
    // and a D child verifies under T', and under T for no labelling of D's child.
    let (d, d_txs) = program_d(&[3]);
    assert_eq!(
        ZkChild::announced(&d, &d_txs[0].0, &d_txs[0].1).unwrap(),
        ZkChild::announced(&programs[0], &txs[0][0].0, &txs[0][0].1).unwrap(),
        "D has A's shape"
    );
    let wide = ProgramTable::new(&[refs[0], refs[1], refs[2], &d]).unwrap();
    let d_tx: MixedChild = (3, d_txs[0].0, d_txs[0].1.clone());
    let (wide_leaf, _) = prove_leaf_mixed::<StableProver>(&wide, [F192::ZERO; 2], &[tx(0, 0), d_tx.clone()], 1, &ok)
        .expect("a leaf of T'");
    let wide_members = [(0, txs[0][0].0), (3, d_txs[0].0)];
    assert!(wide_leaf.verify_mixed(&wide, &wide_members, &ok));
    for slot in 0..MIXED_PROGRAMS {
        let relabelled = [(0, txs[0][0].0), (slot, d_txs[0].0)];
        assert!(
            !wide_leaf.verify_mixed(&table, &relabelled, &ok),
            "D's child as slot {slot} of T"
        );
    }
    // A D child in a leaf of T: under T's table, under D's slot (unused in T) or any of T's programs' slots.
    let tables = |h: &mut Hints| *h.entry_mut("tree_programs", 0) = table.ivs.iter().flatten().copied().collect();
    assert!(run_forged(&wide, wide.digest, std::slice::from_ref(&d_tx), &ok, |_| ()).is_ok());
    assert!(
        run_forged(&wide, table.digest, std::slice::from_ref(&d_tx), &ok, tables).is_err(),
        "D under T"
    );
    for slot in 0..programs.len() {
        let refused = run_forged(&wide, table.digest, std::slice::from_ref(&d_tx), &ok, |h| {
            tables(h);
            let entry = h.entry_mut("tree_mixed_child", 0);
            for k in 0..MIXED_PROG_BITS {
                entry[2 + k] = bit(slot, k);
            }
        });
        assert!(refused.is_err(), "D's child as slot {slot} of T");
    }
    // A node over a leaf of T and one of T': the host refuses it under either table; the guest refuses a node of T'
    // whose witness names T's digest, which rebuilds its children's statements under T.
    let mut h = wide_leaf.h_out;
    let mut wide_leaves = vec![wide_leaf];
    let (leaf, _) = prove_leaf_mixed::<StableProver>(&wide, h, &[tx(1, 0)], 1, &ok).expect("a leaf of T'");
    h = leaf.h_out;
    wide_leaves.push(leaf);
    let _ = h;
    assert!(prove_node_mixed::<StableProver>(&table, &[leaves[0].clone(), wide_leaves[1].clone()], 1, &ok).is_err());
    assert!(prove_node_mixed::<StableProver>(&wide, &[leaves[0].clone(), wide_leaves[1].clone()], 1, &ok).is_err());
    let (node, hints) =
        node_witness::<StableProver>(guests, wide.digest, &wide.words, &wide_leaves).expect("a node of T'");
    assert!(execute(&guests.node, &hints.0, node.statement(guests, wide.digest)).is_ok());
    let (node, mut hints) =
        node_witness::<StableProver>(guests, wide.digest, &wide.words, &wide_leaves).expect("a node of T'");
    hints.entry_mut("tree_node_meta", 0)[2..4].copy_from_slice(&table.digest);
    assert!(
        execute(&guests.node, &hints.0, node.statement(guests, table.digest)).is_err(),
        "a node of T over leaves of T'"
    );
}

/// The test source with its first line of arithmetic reading another word: program D, of the test program's shape at
/// 1024 steps but another bytecode, and its zk children of `seeds`.
fn program_d(seeds: &[u64]) -> (Program, Txs) {
    let source = crate::tree::tests::SOURCE.replace("acc[1] = w[0] + w[2]", "acc[1] = w[1] + w[2]");
    assert_ne!(source, crate::tree::tests::SOURCE);
    let steps = BTreeMap::from([("STEPS_PLACEHOLDER".to_string(), "1024".to_string())]);
    let program = Program::from(zkdsl_compiler::compile(
        &zkdsl_compiler::parse_with_replacements(&source, &steps).unwrap(),
    ));
    let txs = seeds
        .iter()
        .map(|&seed| {
            let (w, public_input) = crate::tree::tests::test_witness(seed);
            let witness = vec![("secret".to_string(), vec![w])];
            let mut randomness = verifier::zk::ZkStream::new([seed as u8; 32]);
            let (proof, _) = lean_vm_core::cpu::prove_zk(&program, &witness, public_input, 4, &mut randomness).unwrap();
            (public_input, proof)
        })
        .collect();
    (program, txs)
}

/// The bytes of a mixed root for a verifier outside this crate (the WASM benchmark): the members, each its slot (one
/// byte) and its public input's 32 bytes, after their count (u32); the claims, each its word count (u32) and its words
/// (24 bytes each, the limbs little-endian), after their count; then the proof, after its length (u32).
fn root_bytes(root: &TreeProof, members: &[Member]) -> Vec<u8> {
    let mut out = (members.len() as u32).to_le_bytes().to_vec();
    for (slot, pi) in members {
        out.push(*slot as u8);
        out.extend(public_input_bytes(pi));
    }
    let claims: Vec<&Claim> = [&root.foreign]
        .into_iter()
        .chain(root.bytecodes.iter().flatten())
        .collect();
    out.extend((claims.len() as u32).to_le_bytes());
    for claim in claims {
        out.extend((claim.point.len() as u32 + 1).to_le_bytes());
        out.extend(crate::cells::word_bytes(claim.words()));
    }
    out.extend((root.proof.len() as u32).to_le_bytes());
    out.extend(&root.proof);
    out
}

/// TzEL's 11 programs in one mixed tree: a batch of `MIXED_BATCH` members (default 64) cycling over a shield, a
/// 2-input transfer and a 1-input unshield on TzEL's proofs (`TZEL_ZK_FIXTURES`), in leaves of 16 at rate 1/2 and a
/// root over them at 1/4, as TzEL's batches are built (`batch_wire::BATCH_*`). The table is TzEL's, in its order
/// (transfers of 1 to 5 inputs, unshields of 1 to 5, the shield), and the shapes `ZkShapes::TZEL`. The root verifies
/// and is refused on two members of different programs swapped and on a member relabelled. Prints each leaf's and
/// the root's cycles and proving time, the root's size and its native verification time; with `MIXED_BATCH_OUT`, writes
/// there the root (`root.bin`, [`root_bytes`]), the guests' and the programs' prepared bytecodes (`leaf.prepared`,
/// `node.prepared`, `program_<slot>.prepared`) for the WASM benchmark.
#[test]
#[ignore = "slow, and needs TzEL's zk proofs (TZEL_ZK_FIXTURES)"]
fn tzels_programs_aggregate_in_one_mixed_root() {
    use crate::zk_child::TZEL_KBC;
    use crate::zk_child::tests::tzel_fixtures;
    use std::time::Instant;
    StableProver::init();
    let fixtures = tzel_fixtures();
    // The fixtures' order is the shield, transfers of 1 to 5 inputs, unshields of 1 to 5; TzEL's table's puts the
    // shield last.
    let order: Vec<usize> = (1..11).chain([0]).collect();
    let programs: Vec<&Program> = order.iter().map(|&i| &fixtures[i].1).collect();
    let table = ProgramTable::new(&programs).unwrap();
    assert_eq!(table.kbc, TZEL_KBC);
    let shapes = ZkShapes::TZEL;
    let guests = table.guests(&shapes);
    eprintln!(
        "TzEL mixed guests: 2^{} instructions (leaf code {}, node code {})",
        guests.log_size,
        guests.leaf.code_len(),
        guests.node.code_len()
    );
    // The shield (slot 10), a 2-input transfer (slot 1), a 1-input unshield (slot 5).
    let kinds = [10, 1, 5];
    let n: usize = std::env::var("MIXED_BATCH").map_or(64, |n| n.parse().unwrap());
    let batch: Vec<MixedChild> = (0..n)
        .map(|i| {
            let slot = kinds[i % 3];
            let (_, pi, proof) = &fixtures[order[slot]].2[(i / 3) % 2];
            (slot, *pi, proof.clone())
        })
        .collect();
    let members: Vec<Member> = batch.iter().map(|(slot, pi, _)| (*slot, *pi)).collect();

    // The cycles of a mixed leaf of 1, 2 and 16 children against a one-program zk leaf's (`tree::zk`) on the same
    // children, the 2-input transfer's.
    let transfer = &fixtures[order[1]];
    let one_program: Vec<([F192; 2], Vec<u8>)> = (0..16)
        .map(|i| {
            let (_, pi, proof) = &transfer.2[i % 2];
            (*pi, proof.clone())
        })
        .collect();
    let as_mixed: Vec<MixedChild> = one_program.iter().map(|(pi, proof)| (1, *pi, proof.clone())).collect();
    for n in [1, 2, 16] {
        let mixed = mixed_leaf_cycles::<StableProver>(&table, &as_mixed[..n], &shapes).unwrap();
        let zk = crate::tree::zk_leaf_cycles::<StableProver>(&transfer.1, &one_program[..n], &shapes).unwrap();
        eprintln!("leaf of {n} 2-input transfers: mixed {mixed} cycles, one-program {zk}");
    }
    eprintln!(
        "mixed leaf of 16 of three programs: {} cycles",
        mixed_leaf_cycles::<StableProver>(&table, &batch[..16], &shapes).unwrap()
    );

    let mut h = [F192::ZERO; 2];
    let mut leaves = vec![];
    for group in batch.chunks(16) {
        let start = Instant::now();
        let (leaf, stats) = prove_leaf_mixed::<StableProver>(&table, h, group, 1, &shapes).expect("a mixed leaf");
        eprintln!(
            "mixed leaf of {}: {} cycles, proved in {:.2?}, {} bytes",
            group.len(),
            stats.cycles,
            start.elapsed(),
            leaf.size()
        );
        h = leaf.h_out;
        leaves.push(leaf);
    }
    let root = if leaves.len() == 1 {
        leaves.pop().unwrap()
    } else {
        let start = Instant::now();
        let (root, stats) = prove_node_mixed::<StableProver>(&table, &leaves, 2, &shapes).expect("a mixed root");
        eprintln!(
            "mixed root over {} leaves: {} cycles, proved in {:.2?}",
            leaves.len(),
            stats.cycles,
            start.elapsed()
        );
        root
    };
    let start = Instant::now();
    assert!(root.verify_mixed(&table, &members, &shapes), "the mixed root");
    eprintln!(
        "mixed root of {n} members: {} bytes, verified natively in {:.2?}",
        root.size(),
        start.elapsed()
    );
    // The foreign claim alone: every program's bytecode at one point.
    let start = Instant::now();
    assert!(table.holds(&root.foreign));
    eprintln!(
        "its foreign claim, on 11 programs, evaluated in {:.2?}",
        start.elapsed()
    );
    let mut other = members.clone();
    other.swap(0, 1);
    assert!(
        !root.verify_mixed(&table, &other, &shapes),
        "members of two programs swapped"
    );
    let mut other = members.clone();
    other[2].0 = 6;
    assert!(!root.verify_mixed(&table, &other, &shapes), "a member relabelled");

    if let Ok(dir) = std::env::var("MIXED_BATCH_OUT") {
        let dir = std::path::PathBuf::from(dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("root.bin"), root_bytes(&root, &members)).unwrap();
        std::fs::write(dir.join("leaf.prepared"), guests.leaf.bytecode().to_prepared()).unwrap();
        std::fs::write(dir.join("node.prepared"), guests.node.bytecode().to_prepared()).unwrap();
        for (slot, program) in programs.iter().enumerate() {
            std::fs::write(
                dir.join(format!("program_{slot}.prepared")),
                program.bytecode().to_prepared(),
            )
            .unwrap();
        }
    }
}
