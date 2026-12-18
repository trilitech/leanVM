//! Aggregation trees over proofs of a foreign program (`doc/zk-aggregation.md`, section 2): leaves that verify plain
//! proofs of the program, and internal nodes that verify leaves or other internal nodes, to any depth.
//!
//! Both guests are upstream's `guests/lean_ethereum.py` without its `main`, then `guests/tree_batch.py`, then their own
//! `main` (`guests/tree_leaf.py`, `guests/tree_node.py`): every function `verify_sub` reaches is upstream's, unchanged.
//! The leaf is compiled at the foreign program's bytecode size. The node is compiled at its own size, a fixed point,
//! and both are padded to the same size (`zkdsl_compiler::compile_padded`), so one `verify_sub` verifies both kinds of
//! child.
//!
//! Each node batches the claims its verifications defer, and those its children carry, into one claim per stacked
//! bytecode: the foreign program's, the leaf's and the node's. Only the root's three are evaluated, natively, by
//! [`TreeProof::verify`], whatever the tree's size.
//!
//! The statements chain the transactions' public inputs end to end (`h_in`, `h_out`), so a root proves the chain over
//! every transaction from zero, whatever the tree's shape.

mod batch;
pub mod mixed;
mod zk;
pub(crate) use zk::{leaf_witness_zk, zk_iv};
pub use zk::{prove_leaf_zk, prove_node_zk, zk_guests, zk_leaf_cycles};

use super::cells::{cell_bytes, count, word_bytes};
use super::child::gen_verify;
use super::error::AggregateError;
use super::guest::GUEST_SOURCE;
use super::hints::{Hints, SubHints};
use super::placeholders::placeholder_map;
pub use batch::Claim;
use batch::{TREE_BATCH_LABEL, Table, batch};
use fiat_shamir_prover::merkle::hash_to_scalars;
use isa::{CompiledProgram, Program, Prover, Stats};
use lean_vm_core::cpu::{from_scalar, public_input_bytes, to_scalar};
use primitives::field::F192;
use std::collections::{BTreeMap, HashMap};
use std::sync::{Mutex, OnceLock};
use zkdsl_compiler::{compile_padded, parse_with_replacements, word_literal};

const BATCH_SOURCE: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../guests/tree_batch.py"));
const LEAF_MAIN: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../guests/tree_leaf.py"));
const NODE_MAIN: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../guests/tree_node.py"));

/// Upstream's guest source with its `main` cut out, from `def main():` to the next top-level definition: the library
/// every tree guest is built on.
pub(crate) fn library() -> String {
    let start = GUEST_SOURCE
        .find("\ndef main():\n")
        .expect("upstream's guest has a main")
        + 1;
    let body = start + "def main():\n".len();
    let end = ["\ndef ", "\n@"]
        .iter()
        .filter_map(|next| GUEST_SOURCE[body..].find(next))
        .min()
        .map_or(GUEST_SOURCE.len(), |at| body + at + 1);
    [&GUEST_SOURCE[..start], &GUEST_SOURCE[end..]].concat()
}

/// The library, then the batch, then `main`.
fn source(main: &str) -> String {
    [&library(), "\n\n", BATCH_SOURCE, "\n\n", main].concat()
}

/// Upstream's placeholders for children of `2^kbc` instructions, and the tree's own.
fn replacements(kbc: usize, foreign_vars: usize) -> BTreeMap<String, String> {
    let mut map = placeholder_map(kbc);
    map.extend(tree_replacements(kbc, foreign_vars));
    map
}

/// The cells a claim of `words` words fills in a statement's preimage, 24 bytes a word: two words to three cells, an
/// odd last one to two ([`word_bytes`]).
fn packed_cells(words: usize) -> usize {
    3 * (words / 2) + 2 * (words % 2)
}

/// The tree's own placeholders, for children of `2^kbc` instructions.
fn tree_replacements(kbc: usize, foreign_vars: usize) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let defer_size = kbc + verifier::layout::BUS_BITS + 1;
    map.insert("TREE_DCELLS".into(), packed_cells(defer_size).to_string());
    map.insert("TREE_FCELLS".into(), packed_cells(foreign_vars + 1).to_string());
    let (label_0, label_1) = verifier::Digest(keccak256::hash(TREE_BATCH_LABEL)).halves();
    map.insert("TREE_LABEL_0".into(), word_literal(label_0));
    map.insert("TREE_LABEL_1".into(), word_literal(label_1));
    map.insert("TREE_FVARS".into(), foreign_vars.to_string());
    map.insert("TREE_FDEFER".into(), (foreign_vars + 1).to_string());
    map
}

/// A tree guest, its bytecode at least `2^min_log_size` instructions.
fn compile_tree(main: &str, kbc: usize, foreign_vars: usize, min_log_size: usize) -> CompiledProgram {
    let ast = parse_with_replacements(&source(main), &replacements(kbc, foreign_vars)).expect("a tree guest parses");
    compile_padded(&ast, min_log_size)
}

fn log_len(compiled: &CompiledProgram) -> usize {
    compiled.prog.len().trailing_zeros() as usize
}

/// A tree's two bytecodes for one foreign bytecode size, both `2^log_size` instructions, and their Fiat-Shamir IVs.
pub struct Guests {
    pub leaf: Program,
    pub node: Program,
    pub log_size: usize,
    pub leaf_iv: [F192; 2],
    pub node_iv: [F192; 2],
}

/// The tree's bytecodes for children of `2^kbc`-instruction programs, compiled once per size.
pub fn guests(kbc: usize) -> &'static Guests {
    static GUESTS: OnceLock<Mutex<HashMap<usize, &'static Guests>>> = OnceLock::new();
    let mut guests = GUESTS.get_or_init(Default::default).lock().unwrap();
    guests.entry(kbc).or_insert_with(|| {
        let foreign_vars = kbc + verifier::layout::BUS_BITS;
        Box::leak(Box::new(Guests::new(foreign_vars, |min_log_size| {
            compile_tree(LEAF_MAIN, kbc, foreign_vars, min_log_size)
        })))
    })
}

impl Guests {
    /// The tree over leaves `leaf(min_log_size)` whose foreign claim has `foreign_vars` variables: the stacked
    /// bytecode's of one program, or a mixed tree's table polynomial's ([`mixed`]).
    fn new(foreign_vars: usize, leaf: impl Fn(usize) -> CompiledProgram) -> Self {
        // The node verifies children of its own size: a fixed point, from the leaf's size up. The leaf is then padded
        // to the same size, which changes nothing in it but its halt pc.
        let mut log_size = log_len(&leaf(0));
        let node = loop {
            let node = compile_tree(NODE_MAIN, log_size, foreign_vars, log_size);
            if log_len(&node) == log_size {
                break node;
            }
            log_size = log_len(&node);
        };
        let leaf = leaf(log_size);
        assert_eq!(log_len(&leaf), log_size, "the leaf fits the node's size");
        let (leaf, node) = (Program::from(leaf), Program::from(node));
        let iv = |p: &Program| hash_to_scalars(&p.bytecode().fiat_shamir_iv());
        let (leaf_iv, node_iv) = (iv(&leaf), iv(&node));
        Guests {
            leaf,
            node,
            log_size,
            leaf_iv,
            node_iv,
        }
    }
}

/// The log size of a program's bytecode, which a leaf is specialised to.
pub(crate) fn kbc_of(program: &Program) -> usize {
    program.prog.len().trailing_zeros() as usize
}

fn iv_of(program: &Program) -> [F192; 2] {
    hash_to_scalars(&program.bytecode().fiat_shamir_iv())
}

fn cell_hash(cells: impl IntoIterator<Item = F192>) -> [F192; 2] {
    hash_to_scalars(&keccak256::hash(&cell_bytes(cells)))
}

/// A statement's digest: its header cells, each a digest half hashed as its two lanes, then each claim's words, 24
/// bytes each, padded to whole cells ([`word_bytes`]; `tree_pack_claim` in the guest).
fn statement_hash<'a>(
    header: impl IntoIterator<Item = F192>,
    claims: impl IntoIterator<Item = &'a Claim>,
) -> [F192; 2] {
    let mut preimage = cell_bytes(header);
    for claim in claims {
        preimage.extend(word_bytes(claim.words()));
    }
    hash_to_scalars(&keccak256::hash(&preimage))
}

/// Whether `pi` is two cells as the hash takes them, each its top limb zero (`cells::cell_bytes`). A member's public
/// input is hashed into its leaf's chain, so a verifier refuses one that is not, rather than hash it.
fn is_cell_pair(pi: &[F192; 2]) -> bool {
    pi.iter().all(|cell| cell.c2 == 0)
}

/// The chain over `public_inputs` from `h`: each link `H(h | pi)`. Panics on a public input whose cell has a non-zero
/// top limb, which no hashed cell has ([`TreeProof::verify`] refuses one instead).
pub fn chain(mut h: [F192; 2], public_inputs: &[[F192; 2]]) -> [F192; 2] {
    for pi in public_inputs {
        h = cell_hash(h.into_iter().chain(*pi));
    }
    h
}

/// A tree node's proof, and the parts of its statement that ride beside it.
#[derive(Clone, Debug)]
pub struct TreeProof {
    /// The chain's ends: the transactions below are the links from `h_in` to `h_out`.
    pub h_in: [F192; 2],
    pub h_out: [F192; 2],
    /// The claim on the foreign program's stacked bytecode.
    pub foreign: Claim,
    /// An internal node's claims on the leaf's and on the node's stacked bytecodes; `None` for a leaf.
    pub bytecodes: Option<[Claim; 2]>,
    pub proof: Vec<u8>,
}

impl TreeProof {
    pub fn is_leaf(&self) -> bool {
        self.bytecodes.is_none()
    }

    /// The statement the proof's public input is, under the foreign program's IV `iv`.
    pub(crate) fn statement(&self, guests: &Guests, iv: [F192; 2]) -> [F192; 2] {
        let ends = self.h_in.into_iter().chain(self.h_out);
        match &self.bytecodes {
            None => statement_hash(iv.into_iter().chain(ends), [&self.foreign]),
            Some([leaf, node]) => {
                let ivs = iv.into_iter().chain(guests.leaf_iv).chain(guests.node_iv);
                statement_hash(ivs.chain(ends), [&self.foreign, leaf, node])
            }
        }
    }

    fn bytecode<'a>(&self, guests: &'a Guests) -> &'a Program {
        if self.is_leaf() { &guests.leaf } else { &guests.node }
    }

    /// The bytes a root posts: the proof and the claims beside it, 24 bytes a word.
    pub fn size(&self) -> usize {
        let claims = self.bytecodes.iter().flatten().chain([&self.foreign]);
        self.proof.len() + 24 * claims.map(|claim| claim.point.len() + 1).sum::<usize>()
    }

    /// Whether this proves that each of `public_inputs`, in order, has a valid plain proof of `program`: the chain
    /// over them runs from zero to `h_out`, the proof verifies on the statement, and each claim is its bytecode's
    /// value at its point. Refuses a public input whose cell has a non-zero top limb, which no chain hashes.
    pub fn verify(&self, program: &Program, public_inputs: &[[F192; 2]]) -> bool {
        self.verify_in(guests(kbc_of(program)), iv_of(program), program, public_inputs)
    }

    /// [`Self::verify`] in the tree `guests`, the program's proofs under the IV `iv`.
    ///
    /// The invariant every acceptance of a node rests on: its three deferred claims are evaluated on their
    /// bytecodes, here. A proof that verifies shows only that the guest ran on its statement, and no guest checks a
    /// deferred claim's value. A zk child's `v*` (`zk_child_meta[2]`) is hinted and is not absorbed before its outer
    /// Spartan's `tau`: the child's checks pin it, through the bytecode row, to the value its proof's bus implies,
    /// not to the program's bytecode, and only this evaluation of the foreign claim ties the two. A node over leaves defers the node bytecode at the all-zeros point
    /// with its value hinted outright. So any path that accepts a node, root or not, without evaluating all three
    /// claims accepts forged ones (`tree::tests::a_root_with_a_wrong_deferred_value_is_refused`).
    fn verify_in(&self, guests: &Guests, iv: [F192; 2], program: &Program, public_inputs: &[[F192; 2]]) -> bool {
        if !public_inputs.iter().all(is_cell_pair) {
            return false;
        }
        self.verify_root(guests, iv, chain([F192::ZERO; 2], public_inputs), |claim| {
            holds(program, claim)
        })
    }

    /// Whether this is a root whose chain runs from zero to `h_out`, whose proof verifies on its statement under the
    /// foreign IV `iv` (a program's, or a mixed tree's table digest) in the tree `guests`, and whose three deferred
    /// claims hold: the foreign one by `foreign`, the leaf's and the node's on their bytecodes. The invariant of
    /// [`Self::verify_in`] is this function's: it evaluates every claim, last.
    fn verify_root(
        &self,
        guests: &Guests,
        iv: [F192; 2],
        h_out: [F192; 2],
        foreign: impl FnOnce(&Claim) -> bool,
    ) -> bool {
        if self.h_in != [F192::ZERO; 2] || self.h_out != h_out {
            return false;
        }
        let statement = self.statement(guests, iv);
        let bytecode = self.bytecode(guests);
        if let Err(error) =
            verifier::verify_execution(bytecode.bytecode(), &public_input_bytes(&statement), &self.proof)
        {
            tracing::debug!(%error, "the tree's proof does not verify");
            return false;
        }
        // Last, one pass over each bytecode, at points the sender chose.
        foreign(&self.foreign)
            && self
                .bytecodes
                .as_ref()
                .is_none_or(|[leaf, node]| holds(&guests.leaf, leaf) && holds(&guests.node, node))
    }
}

/// Whether `claim` holds on `program`'s stacked bytecode: its value is the bytecode's multilinear at its point.
fn holds(program: &Program, claim: &Claim) -> bool {
    let point: Vec<_> = claim.point.iter().map(to_scalar).collect();
    program
        .bytecode()
        .evaluate(&point)
        .is_ok_and(|value| from_scalar(value) == claim.value)
}

/// Each child's replay, one per worker, under `bytecode`.
fn replay<P: Prover>(
    bytecode: &Program,
    children: &[([F192; 2], &[u8])],
) -> Result<Vec<verifier::Summary>, AggregateError> {
    let summaries = P::map_collect(children.len(), |i| {
        let (pi, proof) = children[i];
        verifier::replay_unchecked(bytecode.bytecode(), &public_input_bytes(&pi), proof)
    });
    summaries
        .into_iter()
        .collect::<Result<_, _>>()
        .map_err(|_| AggregateError::InvalidChild)
}

/// Each child's fresh claim on `table`, at the point its verification defers, with its sums.
fn fresh_claims<P: Prover>(table: &Table, points: &[Vec<verifier::E>]) -> Vec<(Claim, Vec<F192>)> {
    points
        .iter()
        .map(|point| {
            let point: Vec<F192> = point.iter().copied().map(from_scalar).collect();
            let sums = table.sums::<P>(&point);
            let value = table.value(&sums, &point);
            (Claim { point, value }, sums)
        })
        .collect()
}

/// Carried claims on `table`, with their sums.
fn carried_claims<'a, P: Prover>(
    table: &Table,
    claims: impl IntoIterator<Item = &'a Claim>,
) -> Vec<(Claim, Vec<F192>)> {
    claims
        .into_iter()
        .map(|claim| (claim.clone(), table.sums::<P>(&claim.point)))
        .collect()
}

/// Each child's verification witness, one child per worker.
fn verify_hints<P: Prover>(
    hints: &mut Hints,
    kbc: usize,
    summaries: &[verifier::Summary],
) -> Result<(), AggregateError> {
    for verified in P::map_collect(summaries.len(), |i| gen_verify(kbc, &summaries[i])) {
        hints.extend(verified?);
    }
    Ok(())
}

fn prove<P: Prover>(
    program: &Program,
    hints: Hints,
    statement: [F192; 2],
    log_inv_rate: usize,
) -> Result<(Vec<u8>, Stats), AggregateError> {
    P::prove(
        program,
        &hints.witness(),
        statement.map(|x| to_scalar(&x)),
        log_inv_rate,
    )
    .map_err(|error| {
        tracing::debug!(%error, "proving failed");
        AggregateError::ProvingFailed
    })
}

/// A child's verification witness, and the point its verification defers its bytecode claim to.
type Verified = Result<(SubHints, Vec<verifier::E>), AggregateError>;

/// A leaf over `children` of `program`, its chain from `h_in`, under the IV `iv`: the leaf, its
/// proof left empty, and its witness. `verify` makes each child's verification witness, one child per worker.
fn leaf_witness<P: Prover>(
    iv: [F192; 2],
    program: &Program,
    h_in: [F192; 2],
    children: &[([F192; 2], Vec<u8>)],
    verify: impl Fn(&[F192; 2], &[u8]) -> Verified + Sync,
) -> Result<(TreeProof, Hints), AggregateError> {
    if children.is_empty() || children.len() > super::MAX_RECURSIONS {
        return Err(AggregateError::InvalidInput("1 to MAX_RECURSIONS children"));
    }
    let table = Table::new(program.stacked_bytecode());
    let verified = P::map_collect(children.len(), |i| verify(&children[i].0, &children[i].1));
    let mut hints = Hints::default();
    hints.push(
        "tree_leaf_meta",
        vec![count(children.len()), iv[0], iv[1], h_in[0], h_in[1]],
    );
    let mut points = Vec::with_capacity(children.len());
    for ((pi, _), child) in children.iter().zip(verified) {
        let (sub, point) = child?;
        hints.push("tree_child_pi", pi.to_vec());
        hints.extend(sub);
        points.push(point);
    }
    let (batch_hints, foreign) = batch::<P>(&table, &fresh_claims::<P>(&table, &points))?;
    hints.extend(batch_hints);
    let public_inputs: Vec<_> = children.iter().map(|(pi, _)| *pi).collect();
    let leaf = TreeProof {
        h_in,
        h_out: chain(h_in, &public_inputs),
        foreign,
        bytecodes: None,
        proof: vec![],
    };
    Ok((leaf, hints))
}

/// A leaf over plain proofs of `program`, `children` their public inputs and proofs, its chain starting at `h_in`,
/// proved on `P` at `log_inv_rate`. Returns it and the prover's statistics.
pub fn prove_leaf<P: Prover>(
    program: &Program,
    h_in: [F192; 2],
    children: &[([F192; 2], Vec<u8>)],
    log_inv_rate: usize,
) -> Result<(TreeProof, Stats), AggregateError> {
    let (kbc, iv) = (kbc_of(program), iv_of(program));
    let guests = guests(kbc);
    let (mut leaf, hints) = leaf_witness::<P>(iv, program, h_in, children, |pi, proof| {
        let summary = verifier::replay_unchecked(program.bytecode(), &public_input_bytes(pi), proof)
            .map_err(|_| AggregateError::InvalidChild)?;
        Ok((gen_verify(kbc, &summary)?, summary.bytecode_point))
    })?;
    let (proof, stats) = prove::<P>(&guests.leaf, hints, leaf.statement(guests, iv), log_inv_rate)?;
    leaf.proof = proof;
    Ok((leaf, stats))
}

/// An internal node over `children`, all leaves or all internal nodes of trees over `program`, their chains joined end
/// to end, proved on `P` at `log_inv_rate`. Returns it and the prover's statistics.
pub fn prove_node<P: Prover>(
    program: &Program,
    children: &[TreeProof],
    log_inv_rate: usize,
) -> Result<(TreeProof, Stats), AggregateError> {
    prove_node_in::<P>(
        guests(kbc_of(program)),
        iv_of(program),
        program.stacked_bytecode(),
        children,
        log_inv_rate,
    )
}

/// [`prove_node`] in the tree `guests`, under the foreign IV `iv`, the foreign claims on `foreign` (a stacked
/// bytecode, or a mixed tree's table polynomial).
fn prove_node_in<P: Prover>(
    guests: &Guests,
    iv: [F192; 2],
    foreign: &[u64],
    children: &[TreeProof],
    log_inv_rate: usize,
) -> Result<(TreeProof, Stats), AggregateError> {
    let (mut node, hints) = node_witness::<P>(guests, iv, foreign, children)?;
    let (proof, stats) = prove::<P>(&guests.node, hints, node.statement(guests, iv), log_inv_rate)?;
    node.proof = proof;
    Ok((node, stats))
}

/// An internal node over `children` in the tree `guests`, unproven: the node (its proof empty) and its witness.
fn node_witness<P: Prover>(
    guests: &Guests,
    iv: [F192; 2],
    foreign: &[u64],
    children: &[TreeProof],
) -> Result<(TreeProof, Hints), AggregateError> {
    if children.len() < 2 || children.len() > super::MAX_RECURSIONS {
        return Err(AggregateError::InvalidInput("2 to MAX_RECURSIONS children"));
    }
    node_witness_of_any::<P>(guests, iv, foreign, children)
}

/// [`node_witness`] over any number of children, for a test to show the guest refuses a count the host does not
/// build.
fn node_witness_of_any<P: Prover>(
    guests: &Guests,
    iv: [F192; 2],
    foreign: &[u64],
    children: &[TreeProof],
) -> Result<(TreeProof, Hints), AggregateError> {
    let leaves = children[0].is_leaf();
    if children.iter().any(|child| child.is_leaf() != leaves) {
        return Err(AggregateError::InvalidInput(
            "children all leaves or all internal nodes",
        ));
    }
    if children.windows(2).any(|pair| pair[0].h_out != pair[1].h_in) {
        return Err(AggregateError::InvalidInput("children whose chains join end to end"));
    }
    let (foreign_table, leaf_table, node_table) = (
        Table::new(foreign),
        Table::new(guests.leaf.stacked_bytecode()),
        Table::new(guests.node.stacked_bytecode()),
    );
    let bytecode = children[0].bytecode(guests);
    let statements: Vec<_> = children.iter().map(|child| child.statement(guests, iv)).collect();
    let replays: Vec<_> = statements
        .iter()
        .zip(children)
        .map(|(s, c)| (*s, c.proof.as_slice()))
        .collect();
    let summaries = replay::<P>(bytecode, &replays)?;

    let mut hints = Hints::default();
    let h_in = children[0].h_in;
    let flag = if leaves { F192::ONE } else { F192::ZERO };
    let mut meta = vec![count(children.len()), flag];
    meta.extend(iv.into_iter().chain(guests.leaf_iv).chain(guests.node_iv).chain(h_in));
    hints.push("tree_node_meta", meta);
    for child in children {
        hints.push("tree_child_out", child.h_out.to_vec());
        hints.push("tree_child_f", child.foreign.words().collect());
        if let Some([leaf, node]) = &child.bytecodes {
            hints.push("tree_child_l", leaf.words().collect());
            hints.push("tree_child_i", node.words().collect());
        }
    }
    verify_hints::<P>(&mut hints, guests.log_size, &summaries)?;

    // One batch per bytecode, in the guest's order: the foreign program's, the leaf's, the node's.
    let carried = |i: usize| {
        children
            .iter()
            .map(move |child| &child.bytecodes.as_ref().expect("internal")[i])
    };
    let (batch_hints, foreign) = batch::<P>(
        &foreign_table,
        &carried_claims::<P>(&foreign_table, children.iter().map(|c| &c.foreign)),
    )?;
    hints.extend(batch_hints);
    let points: Vec<_> = summaries.iter().map(|summary| summary.bytecode_point.clone()).collect();
    let (leaf_claims, node_claims) = if leaves {
        (fresh_claims::<P>(&leaf_table, &points), vec![])
    } else {
        let mut node_claims = fresh_claims::<P>(&node_table, &points);
        node_claims.extend(carried_claims::<P>(&node_table, carried(1)));
        (carried_claims::<P>(&leaf_table, carried(0)), node_claims)
    };
    let (batch_hints, leaf_claim) = batch::<P>(&leaf_table, &leaf_claims)?;
    hints.extend(batch_hints);
    let node_claim = if leaves {
        let zero = Claim::zero(guests.node.stacked_bytecode());
        hints.push("tree_i_zero", vec![zero.value]);
        zero
    } else {
        let (batch_hints, claim) = batch::<P>(&node_table, &node_claims)?;
        hints.extend(batch_hints);
        claim
    };

    let node = TreeProof {
        h_in,
        h_out: children[children.len() - 1].h_out,
        foreign,
        bytecodes: Some([leaf_claim, node_claim]),
        proof: vec![],
    };
    Ok((node, hints))
}

#[cfg(test)]
pub(crate) mod tests;
