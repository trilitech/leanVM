//! Trees over zk-mode proofs of a foreign program: the leaf verifies its children with `verify_sub_zk`
//! (`guests/zk_child.py`, [`crate::zk_child`]), the internal nodes are the plain tree's, and both share one padded
//! size. The leaf's statement carries the zk IV, `Keccak(ZK_TAG || iv)`, where a plain leaf's carries the program's.

use super::*;
use crate::zk_child::{ZkShapes, compile_zk_guest, zk_child_hints};

/// The Fiat-Shamir IV of `program`'s zk-mode proofs, as a zk leaf's statement carries it.
pub(crate) fn zk_iv(program: &Program) -> [F192; 2] {
    hash_to_scalars(&verifier::zk::zk_fiat_shamir_iv(&program.bytecode().fiat_shamir_iv()))
}

/// The tree's bytecodes for zk-mode children of `2^kbc`-instruction programs of `shapes`, compiled once per
/// `(kbc, shapes)`: the leaf is `tree_leaf.py` with `verify_sub_zk` for `verify_sub`, on the zk guest's library.
pub fn zk_guests(kbc: usize, shapes: &ZkShapes) -> &'static Guests {
    static GUESTS: OnceLock<Mutex<HashMap<(usize, ZkShapes), &'static Guests>>> = OnceLock::new();
    let mut guests = GUESTS.get_or_init(Default::default).lock().unwrap();
    guests.entry((kbc, *shapes)).or_insert_with(|| {
        // `verify_sub_zk` has `verify_sub`'s signature: the leaf's one call is swapped, textually.
        let leaf_main = LEAF_MAIN.replace("verify_sub(pi[0]", "verify_sub_zk(pi[0]");
        assert_ne!(leaf_main, LEAF_MAIN, "the leaf verifies its children with verify_sub");
        let main = [BATCH_SOURCE, "\n\n", &leaf_main].concat();
        let foreign_vars = kbc + verifier::layout::BUS_BITS;
        let extra = tree_replacements(kbc, foreign_vars);
        Box::leak(Box::new(Guests::new(foreign_vars, |min_log_size| {
            compile_zk_guest(&main, kbc, shapes, extra.clone(), min_log_size)
        })))
    })
}

/// A zk leaf over `children`, unproven: the leaf (its proof empty) and its witness.
pub(crate) fn leaf_witness_zk<P: Prover>(
    program: &Program,
    h_in: [F192; 2],
    children: &[([F192; 2], Vec<u8>)],
    shapes: &ZkShapes,
) -> Result<(TreeProof, Hints), AggregateError> {
    leaf_witness::<P>(zk_iv(program), program, h_in, children, |pi, proof| {
        zk_child_hints(program.bytecode(), &public_input_bytes(pi), proof, shapes)
    })
}

/// [`prove_leaf`] over zk-mode proofs of `program` of `shapes`.
pub fn prove_leaf_zk<P: Prover>(
    program: &Program,
    h_in: [F192; 2],
    children: &[([F192; 2], Vec<u8>)],
    log_inv_rate: usize,
    shapes: &ZkShapes,
) -> Result<(TreeProof, Stats), AggregateError> {
    let guests = zk_guests(kbc_of(program), shapes);
    let (mut leaf, hints) = leaf_witness_zk::<P>(program, h_in, children, shapes)?;
    let statement = leaf.statement(guests, zk_iv(program));
    let (proof, stats) = prove::<P>(&guests.leaf, hints, statement, log_inv_rate)?;
    leaf.proof = proof;
    Ok((leaf, stats))
}

/// The zk leaf's run over `children`, unproven: its cycles. Fails if the leaf refuses them.
pub fn zk_leaf_cycles<P: Prover>(
    program: &Program,
    children: &[([F192; 2], Vec<u8>)],
    shapes: &ZkShapes,
) -> Result<usize, AggregateError> {
    let guests = zk_guests(kbc_of(program), shapes);
    let (leaf, hints) = leaf_witness_zk::<P>(program, [F192::ZERO; 2], children, shapes)?;
    let statement = leaf.statement(guests, zk_iv(program));
    let execution = lean_vm_core::cpu::execute(&guests.leaf, &hints.0, statement).map_err(|error| {
        tracing::debug!(%error, "the leaf refuses");
        AggregateError::InvalidChild
    })?;
    Ok(execution.cycles)
}

/// [`prove_node`] over trees of zk-mode proofs of `program` of `shapes`.
pub fn prove_node_zk<P: Prover>(
    program: &Program,
    children: &[TreeProof],
    log_inv_rate: usize,
    shapes: &ZkShapes,
) -> Result<(TreeProof, Stats), AggregateError> {
    prove_node_in::<P>(
        zk_guests(kbc_of(program), shapes),
        zk_iv(program),
        program.stacked_bytecode(),
        children,
        log_inv_rate,
    )
}

impl TreeProof {
    /// [`Self::verify`] for a tree over zk-mode proofs of `program` of `shapes`.
    pub fn verify_zk(&self, program: &Program, public_inputs: &[[F192; 2]], shapes: &ZkShapes) -> bool {
        self.verify_in(
            zk_guests(kbc_of(program), shapes),
            zk_iv(program),
            program,
            public_inputs,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::zk_child::ZkChild;
    use crate::zk_child::tests::{shapes, zk_child};
    use lean_vm_core::StableProver;

    /// A tree of four zk-mode transactions of the small program at 1/16: leaves of one and of two, nodes over leaves
    /// and a root over nodes; each verifies, and none on another order, another statement or a wrong claim.
    #[test]
    fn a_tree_of_zk_children_aggregates() {
        StableProver::init();
        let children: Vec<_> = (1..=4).map(|seed| zk_child(seed, 1024)).collect();
        let program = Program::from(children[0].0.clone());
        let ok = shapes(vec![
            ZkChild::announced(&program, &children[0].2, &children[0].3).unwrap(),
        ]);
        let txs: Vec<([F192; 2], Vec<u8>)> = children.iter().map(|(_, _, pi, proof)| (*pi, proof.clone())).collect();
        let statements: Vec<[F192; 2]> = txs.iter().map(|(pi, _)| *pi).collect();
        let guests = zk_guests(kbc_of(&program), &ok);
        eprintln!(
            "zk tree guests: 2^{} instructions (leaf code {}, node code {})",
            guests.log_size,
            guests.leaf.code_len(),
            guests.node.code_len()
        );

        let (pair, stats) =
            prove_leaf_zk::<StableProver>(&program, [F192::ZERO; 2], &txs[..2], 1, &ok).expect("a leaf");
        eprintln!("zk leaf of 2: {} cycles", stats.cycles);
        assert!(pair.verify_zk(&program, &statements[..2], &ok));
        assert!(
            !pair.verify_zk(&program, &[statements[1], statements[0]], &ok),
            "another order"
        );
        assert!(!pair.verify(&program, &statements[..2]), "a plain tree's statement");

        let mut h = [F192::ZERO; 2];
        let mut leaves = vec![];
        for tx in &txs {
            let (leaf, stats) =
                prove_leaf_zk::<StableProver>(&program, h, std::slice::from_ref(tx), 1, &ok).expect("a leaf");
            eprintln!("zk leaf of 1: {} cycles", stats.cycles);
            h = leaf.h_out;
            leaves.push(leaf);
        }
        let (left, stats) = prove_node_zk::<StableProver>(&program, &leaves[..2], 1, &ok).expect("a node over leaves");
        eprintln!("node over 2 zk leaves: {} cycles", stats.cycles);
        let (right, _) = prove_node_zk::<StableProver>(&program, &leaves[2..], 1, &ok).expect("a node over leaves");
        assert!(left.verify_zk(&program, &statements[..2], &ok));
        let (root, stats) =
            prove_node_zk::<StableProver>(&program, &[left.clone(), right.clone()], 1, &ok).expect("a root");
        eprintln!("node over 2 nodes: {} cycles, {} bytes", stats.cycles, root.size());
        assert!(root.verify_zk(&program, &statements, &ok), "a three-level tree");
        let mut swapped = statements.clone();
        swapped.swap(1, 2);
        assert!(!root.verify_zk(&program, &swapped, &ok), "another order");
        let mut other = statements.clone();
        other[3][0] += F192::ONE;
        assert!(!root.verify_zk(&program, &other, &ok), "another statement");
        for i in 0..3 {
            let mut lie = root.clone();
            let [leaf, node] = lie.bytecodes.as_mut().unwrap();
            [&mut lie.foreign, leaf, node][i].value += F192::ONE;
            assert!(
                !lie.verify_zk(&program, &statements, &ok),
                "a wrong deferred value, claim {i}"
            );
        }
        // Reordered children: the host refuses; a leaf over a tampered proof is refused by the guest.
        assert!(prove_node_zk::<StableProver>(&program, &[right, left], 1, &ok).is_err());
        let mut bad = txs[0].clone();
        bad.1[24 * 40] ^= 1;
        assert!(prove_leaf_zk::<StableProver>(&program, [F192::ZERO; 2], &[bad], 1, &ok).is_err());
        let mut forged = leaves[1].clone();
        forged.foreign.value += F192::ONE;
        assert!(prove_node_zk::<StableProver>(&program, &[leaves[0].clone(), forged], 1, &ok).is_err());
    }
}
