use super::*;
use lean_vm_core::StableProver;
use lean_vm_core::cpu::execute;
use std::collections::BTreeMap;
use zkdsl_compiler::compile;

/// The test programs' source: publishes `(x_0 x_1, x_2 + x_3)` of four private words, after `STEPS` steps of field
/// arithmetic.
pub(crate) const SOURCE: &str = r#"
from snark_lib import *

def main():
    w = StackBuf(4)
    hint_witness(w[0:4], "secret")
    acc = HeapBuf(STEPS_PLACEHOLDER + 1)
    acc[1] = w[0] + w[2]
    for i in mul_range(1, GEN ** STEPS_PLACEHOLDER):
        acc[i * GEN] = acc[i] * acc[i] + i
    p = GEN ** 0
    p[1] = w[0] * w[1]
    p[GEN] = w[2] + w[3]
    return
"#;

/// The test program of `steps` steps: a foreign program far smaller than the aggregation guest.
pub(crate) fn test_program(steps: usize) -> Program {
    let steps = BTreeMap::from([("STEPS_PLACEHOLDER".to_string(), steps.to_string())]);
    Program::from(compile(&parse_with_replacements(SOURCE, &steps).unwrap()))
}

/// The private words of transaction `seed`, and its public input. The words lie in `K`, so that the public input's
/// halves keep their top limbs zero.
pub(crate) fn test_witness(seed: u64) -> (Vec<F192>, [F192; 2]) {
    let w: Vec<F192> = (0..4)
        .map(|i| F192::new((seed * 7 + i + 1) ^ (seed << (9 + i)), 0, 0))
        .collect();
    let public_input = [w[0] * w[1], w[2] + w[3]];
    (w, public_input)
}

fn child(program: &Program, seed: u64) -> ([F192; 2], Vec<u8>) {
    let (w, public_input) = test_witness(seed);
    let witness = vec![("secret".to_string(), vec![w.iter().map(to_scalar).collect()])];
    let (proof, _) = StableProver::prove(program, &witness, public_input.map(|x| to_scalar(&x)), 1).unwrap();
    (public_input, proof)
}

/// A three-level tree of four transactions: four leaves of one, two nodes over leaves, a root over nodes. Each node
/// verifies as the root of its own subtree, and none on another order, another statement or a changed claim; a node
/// refuses a child whose statement was tampered with.
#[test]
fn a_tree_of_foreign_children_aggregates() {
    StableProver::init();
    let program = test_program(512);
    let children: Vec<_> = (1..=4).map(|seed| child(&program, seed)).collect();
    let statements: Vec<[F192; 2]> = children.iter().map(|(pi, _)| *pi).collect();
    let guests = guests(kbc_of(&program));
    eprintln!(
        "tree guests: 2^{} instructions (leaf code {}, node code {})",
        guests.log_size,
        guests.leaf.code_len(),
        guests.node.code_len()
    );

    // A leaf of two, verified as a root.
    let (pair, stats) = prove_leaf::<StableProver>(&program, [F192::ZERO; 2], &children[..2], 2).expect("a leaf");
    eprintln!("leaf of 2: {} cycles", stats.cycles);
    assert!(pair.verify(&program, &statements[..2]));
    assert!(!pair.verify(&program, &[statements[1], statements[0]]), "another order");

    let mut h = [F192::ZERO; 2];
    let mut leaves = vec![];
    for (i, c) in children.iter().enumerate() {
        let (leaf, stats) = prove_leaf::<StableProver>(&program, h, std::slice::from_ref(c), 2).expect("a leaf");
        eprintln!("leaf {i}: {} cycles", stats.cycles);
        h = leaf.h_out;
        leaves.push(leaf);
    }
    let (left, stats) = prove_node::<StableProver>(&program, &leaves[..2], 2).expect("a node over leaves");
    eprintln!("node over 2 leaves: {} cycles", stats.cycles);
    let (right, _) = prove_node::<StableProver>(&program, &leaves[2..], 2).expect("a node over leaves");
    assert!(left.verify(&program, &statements[..2]), "a two-level tree");
    assert!(!left.verify(&program, &[statements[1], statements[0]]), "another order");
    assert!(
        !right.verify(&program, &statements[2..]),
        "a subtree whose chain does not start at zero"
    );

    let (root, stats) = prove_node::<StableProver>(&program, &[left.clone(), right.clone()], 2).expect("a root");
    eprintln!("node over 2 nodes: {} cycles, {} bytes", stats.cycles, root.size());
    assert!(root.verify(&program, &statements), "a three-level tree");
    let mut swapped = statements.clone();
    swapped.swap(1, 2);
    assert!(!root.verify(&program, &swapped), "another order");
    assert!(!root.verify(&program, &statements[..3]), "fewer transactions");
    let mut other = statements.clone();
    other[3][0] += F192::ONE;
    assert!(!root.verify(&program, &other), "another statement");
    for i in 0..3 {
        let mut lie = root.clone();
        let [leaf, node] = lie.bytecodes.as_mut().unwrap();
        [&mut lie.foreign, leaf, node][i].value += F192::ONE;
        assert!(!lie.verify(&program, &statements), "a wrong deferred value, claim {i}");
    }

    // The host refuses children that do not join, or of two kinds.
    assert!(prove_node::<StableProver>(&program, &[right.clone(), left.clone()], 2).is_err());
    assert!(prove_node::<StableProver>(&program, &[leaves[1].clone(), right], 2).is_err());
    // The guest refuses a leaf over a tampered proof; the host refuses a child whose carried claim is false, and the
    // guest a node over a child whose statement does not match its proof, with a carried claim edited in its witness.
    let mut bad = children[0].clone();
    bad.1[24 * 40] ^= 1;
    assert!(prove_leaf::<StableProver>(&program, [F192::ZERO; 2], &[bad], 2).is_err());
    let mut forged = leaves[1].clone();
    forged.foreign.value += F192::ONE;
    assert!(prove_node::<StableProver>(&program, &[leaves[0].clone(), forged], 2).is_err());
    let (guests, iv) = (guests, iv_of(&program));
    let (node, mut hints) =
        node_witness::<StableProver>(guests, iv, program.stacked_bytecode(), &leaves[..2]).expect("a node");
    *hints.entry_mut("tree_child_f", 1).last_mut().unwrap() += F192::ONE;
    assert!(prove::<StableProver>(&guests.node, hints, node.statement(guests, iv), 2).is_err());
    // The guest refuses a node of one child, which the host does not build.
    assert!(node_witness::<StableProver>(guests, iv, program.stacked_bytecode(), &leaves[..1]).is_err());
    let (node, hints) =
        node_witness_of_any::<StableProver>(guests, iv, program.stacked_bytecode(), &leaves[..1]).expect("a witness");
    assert!(
        execute(&guests.node, &hints.0, node.statement(guests, iv)).is_err(),
        "a node of one child"
    );
}

/// A node whose proof verifies but whose deferred claim is wrong is refused by [`TreeProof::verify`], and only by its
/// evaluation of the claims (`TreeProof::verify_in`'s invariant): a node over two leaves, its node-bytecode claim at
/// the all-zeros point hinted one off. The guest accepts the forged hint and the proof verifies on the forged
/// statement; the honest node verifies, the forged one does not.
#[test]
fn a_root_with_a_wrong_deferred_value_is_refused() {
    StableProver::init();
    let program = test_program(512);
    let children: Vec<_> = (1..=2).map(|seed| child(&program, seed)).collect();
    let statements: Vec<[F192; 2]> = children.iter().map(|(pi, _)| *pi).collect();
    let (guests, iv) = (guests(kbc_of(&program)), iv_of(&program));
    let mut h = [F192::ZERO; 2];
    let mut leaves = vec![];
    for c in &children {
        let (leaf, _) = prove_leaf::<StableProver>(&program, h, std::slice::from_ref(c), 2).expect("a leaf");
        h = leaf.h_out;
        leaves.push(leaf);
    }
    let node = |forge: bool| {
        let (mut node, mut hints) =
            node_witness::<StableProver>(guests, iv, program.stacked_bytecode(), &leaves).expect("a node");
        if forge {
            hints.entry_mut("tree_i_zero", 0)[0] += F192::ONE;
            node.bytecodes.as_mut().unwrap()[1].value += F192::ONE;
        }
        let statement = node.statement(guests, iv);
        node.proof = prove::<StableProver>(&guests.node, hints, statement, 2)
            .expect("the guest accepts")
            .0;
        let bytes = public_input_bytes(&statement);
        assert!(verifier::verify_execution(guests.node.bytecode(), &bytes, &node.proof).is_ok());
        node
    };
    assert!(node(false).verify(&program, &statements), "the honest node");
    assert!(!node(true).verify(&program, &statements), "a wrong deferred value");
}

/// The tree's batch prover (`tree::batch`) is upstream's `deferred` prover made generic in the bytecode: on
/// upstream's own bytecode, its per-claim sums and values are upstream's.
#[test]
fn the_batch_sums_are_upstreams() {
    let table = Table::new(crate::guest::unified_guest().stacked_bytecode());
    let vars = crate::deferred::bytecode_vars();
    let points: Vec<Vec<F192>> = (0..3u64)
        .map(|seed| {
            (0..vars as u64)
                .map(|i| F192::new(seed * 131 + i + 1, i ^ seed << 17, seed + i))
                .collect()
        })
        .collect();
    let upstream = crate::deferred::bytecode_sums::<StableProver>(&points);
    for (point, sums) in points.iter().zip(&upstream) {
        assert_eq!(&table.sums::<StableProver>(point), sums);
        assert_eq!(table.value(sums, point), crate::deferred::bytecode_value(sums, point));
    }
}
