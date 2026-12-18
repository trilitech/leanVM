//! Mixed trees: one tree, and so one root, over zk-mode proofs of several foreign programs of one bytecode size
//! (`doc/zk-aggregation.md`, section 2.1).
//!
//! The programs form a [`ProgramTable`] of [`MIXED_PROGRAMS`] slots. The leaf (`guests/tree_mixed_leaf.py`) verifies
//! each child under its slot's zk IV, chains `H(h | iv | pi)` so the chain says which program proved each member, and
//! defers each child's bytecode claim `B_j(x) = v*` as the claim `P(bits(j), x) = v*` on the table polynomial
//! `P(b, x) = sum_j eq(b, j) B_j(x)`. The statement carries the table's digest where a one-program tree's carries the
//! program's IV, and the internal nodes are the plain tree's, compiled for `P`'s variables: they batch the claims on
//! `P` as they batch any foreign claim. The root's verifier evaluates `P` once, at one point.

use super::zk::zk_iv;
use super::*;
use crate::zk_child::{ZkShapes, compile_zk_guest, zk_child_hints};

/// The slot's bits: a table has `2^MIXED_PROG_BITS` slots (`TREE_PROG_BITS`).
pub const MIXED_PROG_BITS: usize = 4;
/// The slots of a table (`TREE_NPROGS`).
pub const MIXED_PROGRAMS: usize = 1 << MIXED_PROG_BITS;

const MIXED_LEAF_MAIN: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../guests/tree_mixed_leaf.py"));

/// A member of a mixed batch: its program's slot in the table and its public input.
pub type Member = (usize, [F192; 2]);

/// The programs a mixed tree admits, in slot order, all of one bytecode size: their zk IVs, the table's digest and
/// the table polynomial `P`.
pub struct ProgramTable<'a> {
    programs: Vec<&'a Program>,
    kbc: usize,
    /// The slots' zk IVs, zero past the programs.
    ivs: [[F192; 2]; MIXED_PROGRAMS],
    digest: [F192; 2],
    /// `P` on the hypercube, the slot's bits low: `P[x << MIXED_PROG_BITS | j] = B_j[x]`, zero for an unused slot.
    words: Vec<u64>,
}

impl<'a> ProgramTable<'a> {
    /// The table of `programs`, slot `j` the `j`-th. Refuses none or more than [`MIXED_PROGRAMS`], programs of
    /// different bytecode sizes, and a program twice.
    pub fn new(programs: &[&'a Program]) -> Result<Self, AggregateError> {
        if programs.is_empty() || programs.len() > MIXED_PROGRAMS {
            return Err(AggregateError::InvalidInput("1 to MIXED_PROGRAMS programs"));
        }
        let kbc = kbc_of(programs[0]);
        if programs.iter().any(|p| kbc_of(p) != kbc) {
            return Err(AggregateError::InvalidInput("programs of one bytecode size"));
        }
        let mut ivs = [[F192::ZERO; 2]; MIXED_PROGRAMS];
        for (slot, program) in ivs.iter_mut().zip(programs) {
            *slot = zk_iv(program);
        }
        if (1..programs.len()).any(|j| ivs[..j].contains(&ivs[j])) {
            return Err(AggregateError::InvalidInput("each program once"));
        }
        let digest = cell_hash(ivs.iter().flatten().copied());
        let n = programs[0].stacked_bytecode().len();
        let mut words = vec![0; n << MIXED_PROG_BITS];
        for (j, program) in programs.iter().enumerate() {
            for (x, &word) in program.stacked_bytecode().iter().enumerate() {
                words[x << MIXED_PROG_BITS | j] = word;
            }
        }
        Ok(Self {
            programs: programs.to_vec(),
            kbc,
            ivs,
            digest,
            words,
        })
    }

    /// The table's digest, which a mixed tree's statements carry: the hash of its slots' zk IVs, each a digest's two
    /// cells, the unused slots zero.
    pub fn digest(&self) -> [F192; 2] {
        self.digest
    }

    /// The slot of `program`, if the table holds it.
    pub fn slot(&self, program: &Program) -> Option<usize> {
        self.programs.iter().position(|p| zk_iv(p) == zk_iv(program))
    }

    /// The zk IV of slot `slot`'s program.
    pub fn iv(&self, slot: usize) -> [F192; 2] {
        self.ivs[slot]
    }

    /// The tree guests every table of `2^kbc`-instruction programs of `shapes` shares.
    fn guests(&self, shapes: &ZkShapes) -> &'static Guests {
        mixed_guests(self.kbc, shapes)
    }

    /// The mixed chain over `members` from `h`: each link `H(h | iv | pi)`, `iv` the zk IV of the member's program.
    /// `None` if a member names a slot the table does not fill, or has a public input with a cell whose top limb is
    /// not zero, which no hashed cell has (`cells::cell_bytes`) and so no leaf's member.
    pub fn chain(&self, mut h: [F192; 2], members: &[Member]) -> Option<[F192; 2]> {
        for &(slot, pi) in members {
            if slot >= self.programs.len() || !is_cell_pair(&pi) {
                return None;
            }
            h = cell_hash(h.into_iter().chain(self.ivs[slot]).chain(pi));
        }
        Some(h)
    }

    /// Whether `claim` holds on `P`: each program's bytecode evaluated at the claim's high coordinates `x`, weighed by
    /// `eq(b, j)` at its low ones `b`. An unused slot's bytecode is zero.
    pub fn holds(&self, claim: &Claim) -> bool {
        let n_vars = self.words.len().trailing_zeros() as usize;
        if claim.point.len() != n_vars {
            return false;
        }
        let (bits, x) = claim.point.split_at(MIXED_PROG_BITS);
        let x: Vec<_> = x.iter().map(to_scalar).collect();
        // The programs share `x`, so their eq tables are computed once (`Bytecode::evaluate_many`).
        let bytecodes: Vec<&verifier::Bytecode> = self.programs.iter().map(|p| p.bytecode()).collect();
        let Ok(values) = verifier::Bytecode::evaluate_many(&bytecodes, &x) else {
            return false;
        };
        let value: F192 = values
            .into_iter()
            .enumerate()
            .map(|(j, at)| {
                let eq: F192 = (0..MIXED_PROG_BITS)
                    .map(|k| if j >> k & 1 == 1 { bits[k] } else { F192::ONE + bits[k] })
                    .product();
                eq * from_scalar(at)
            })
            .sum();
        value == claim.value
    }
}

/// The placeholders of the mixed leaf's own: the table's slots, their bits and their cells.
fn mixed_replacements() -> BTreeMap<String, String> {
    BTreeMap::from([
        ("TREE_PROG_BITS".into(), MIXED_PROG_BITS.to_string()),
        ("TREE_NPROGS".into(), MIXED_PROGRAMS.to_string()),
        ("TREE_PROG_CELLS".into(), (2 * MIXED_PROGRAMS).to_string()),
    ])
}

/// The mixed tree's bytecodes for zk-mode children of `2^kbc`-instruction programs of `shapes`, compiled once per
/// `(kbc, shapes)`: the leaf is `tree_mixed_leaf.py` on the zk guest's library; the node is the plain tree's, its
/// foreign claim on `P`, of [`MIXED_PROG_BITS`] more variables than a bytecode's. Any table of such programs uses
/// them: the table rides the statements.
pub fn mixed_guests(kbc: usize, shapes: &ZkShapes) -> &'static Guests {
    static GUESTS: OnceLock<Mutex<HashMap<(usize, ZkShapes), &'static Guests>>> = OnceLock::new();
    let mut guests = GUESTS.get_or_init(Default::default).lock().unwrap();
    guests.entry((kbc, *shapes)).or_insert_with(|| {
        Box::leak(Box::new(Guests::new(mixed_foreign_vars(kbc), |min_log_size| {
            compile_mixed_leaf(MIXED_LEAF_MAIN, kbc, shapes, min_log_size)
        })))
    })
}

/// The variables of `P` over `2^kbc`-instruction programs: the slot's bits, then a stacked bytecode's.
fn mixed_foreign_vars(kbc: usize) -> usize {
    MIXED_PROG_BITS + kbc + verifier::layout::BUS_BITS
}

/// The mixed leaf whose `main` is `leaf_main` (`tree_mixed_leaf.py`, or a test's mutant of it), on `tree_batch.py` and
/// the zk guest's library, for `2^kbc`-instruction programs of `shapes`, padded to at least `2^min_log_size`.
fn compile_mixed_leaf(leaf_main: &str, kbc: usize, shapes: &ZkShapes, min_log_size: usize) -> isa::CompiledProgram {
    let mut extra = tree_replacements(kbc, mixed_foreign_vars(kbc));
    extra.extend(mixed_replacements());
    compile_zk_guest(&mixed_leaf_source(leaf_main), kbc, shapes, extra, min_log_size)
}

/// The mixed leaf's own source, before the zk guest's library: `tree_batch.py`, then `leaf_main`.
fn mixed_leaf_source(leaf_main: &str) -> String {
    [BATCH_SOURCE, "\n\n", leaf_main].concat()
}

/// A mixed leaf's child: its program's slot, its public input and its zk proof.
pub type MixedChild = (usize, [F192; 2], Vec<u8>);

/// A mixed leaf over `children`, its chain from `h_in`, unproven: the leaf (its proof empty) and its witness.
pub(crate) fn leaf_witness_mixed<P: Prover>(
    table: &ProgramTable,
    h_in: [F192; 2],
    children: &[MixedChild],
    shapes: &ZkShapes,
) -> Result<(TreeProof, Hints), AggregateError> {
    leaf_witness_mixed_bits::<P>(table, h_in, children, shapes, slot_bits)
}

/// The bits of `slot`, lowest first: the slot's coordinates in `P`.
fn slot_bits(slot: usize) -> Vec<F192> {
    (0..MIXED_PROG_BITS)
        .map(|k| if slot >> k & 1 == 1 { F192::ONE } else { F192::ZERO })
        .collect()
}

/// [`leaf_witness_mixed`], each child's slot named in the witness and in its claim's point by `bits(slot)`: the
/// slot's bits, or, for a test of the leaf's boolean check, others.
fn leaf_witness_mixed_bits<P: Prover>(
    table: &ProgramTable,
    h_in: [F192; 2],
    children: &[MixedChild],
    shapes: &ZkShapes,
    bits: impl Fn(usize) -> Vec<F192>,
) -> Result<(TreeProof, Hints), AggregateError> {
    if children.is_empty() || children.len() > crate::MAX_RECURSIONS {
        return Err(AggregateError::InvalidInput("1 to MAX_RECURSIONS children"));
    }
    if children.iter().any(|&(slot, _, _)| slot >= table.programs.len()) {
        return Err(AggregateError::InvalidInput("children of the table's programs"));
    }
    if !children.iter().all(|(_, pi, _)| is_cell_pair(pi)) {
        return Err(AggregateError::InvalidInput("public inputs of zero top limbs"));
    }
    let verified = P::map_collect(children.len(), |i| {
        let (slot, pi, proof) = &children[i];
        zk_child_hints(table.programs[*slot].bytecode(), &public_input_bytes(pi), proof, shapes)
    });
    let mut hints = Hints::default();
    hints.push("tree_mixed_leaf_meta", vec![count(children.len()), h_in[0], h_in[1]]);
    hints.push("tree_programs", table.ivs.iter().flatten().copied().collect());
    let p = Table::new(&table.words);
    let mut claims = Vec::with_capacity(children.len());
    for ((slot, pi, _), child) in children.iter().zip(verified) {
        let (sub, x) = child?;
        let bits = bits(*slot);
        let mut entry = pi.to_vec();
        entry.extend(&bits);
        hints.push("tree_mixed_child", entry);
        hints.extend(sub);
        let point: Vec<F192> = bits.into_iter().chain(x.into_iter().map(from_scalar)).collect();
        let sums = p.sums::<P>(&point);
        let value = p.value(&sums, &point);
        claims.push((Claim { point, value }, sums));
    }
    let (batch_hints, foreign) = batch::<P>(&p, &claims)?;
    hints.extend(batch_hints);
    let members: Vec<Member> = children.iter().map(|(slot, pi, _)| (*slot, *pi)).collect();
    let leaf = TreeProof {
        h_in,
        h_out: table.chain(h_in, &members).expect("the children were checked"),
        foreign,
        bytecodes: None,
        proof: vec![],
    };
    Ok((leaf, hints))
}

/// A mixed leaf over zk-mode proofs of `table`'s programs of `shapes`, `children` each its program's slot, public
/// input and proof, its chain starting at `h_in`, proved on `P` at `log_inv_rate`.
pub fn prove_leaf_mixed<P: Prover>(
    table: &ProgramTable,
    h_in: [F192; 2],
    children: &[MixedChild],
    log_inv_rate: usize,
    shapes: &ZkShapes,
) -> Result<(TreeProof, Stats), AggregateError> {
    let guests = table.guests(shapes);
    let (mut leaf, hints) = leaf_witness_mixed::<P>(table, h_in, children, shapes)?;
    let statement = leaf.statement(guests, table.digest);
    let (proof, stats) = prove::<P>(&guests.leaf, hints, statement, log_inv_rate)?;
    leaf.proof = proof;
    Ok((leaf, stats))
}

/// The mixed leaf's run over `children`, unproven: its cycles. Fails if the leaf refuses them.
pub fn mixed_leaf_cycles<P: Prover>(
    table: &ProgramTable,
    children: &[MixedChild],
    shapes: &ZkShapes,
) -> Result<usize, AggregateError> {
    let guests = table.guests(shapes);
    let (leaf, hints) = leaf_witness_mixed::<P>(table, [F192::ZERO; 2], children, shapes)?;
    run(&guests.leaf, &hints, leaf.statement(guests, table.digest))
}

/// `bytecode`'s run on `hints` and `statement`, unproven: its cycles.
fn run(bytecode: &Program, hints: &Hints, statement: [F192; 2]) -> Result<usize, AggregateError> {
    let execution = lean_vm_core::cpu::execute(bytecode, &hints.0, statement).map_err(|error| {
        tracing::debug!(%error, "the guest refuses");
        AggregateError::InvalidChild
    })?;
    Ok(execution.cycles)
}

/// An internal node over `children`, all mixed leaves or all internal nodes of mixed trees over `table`, their chains
/// joined end to end, proved on `P` at `log_inv_rate`.
pub fn prove_node_mixed<P: Prover>(
    table: &ProgramTable,
    children: &[TreeProof],
    log_inv_rate: usize,
    shapes: &ZkShapes,
) -> Result<(TreeProof, Stats), AggregateError> {
    prove_node_in::<P>(table.guests(shapes), table.digest, &table.words, children, log_inv_rate)
}

impl TreeProof {
    /// Whether this proves that each of `members`, in order, has a valid zk-mode proof of its slot's program of
    /// `table` on its public input: the mixed chain over them runs from zero to `h_out`, the proof verifies on the
    /// statement under the table's digest, and each deferred claim holds, the foreign one on `P` (every program's
    /// bytecode at one point). [`Self::verify_root`] evaluates them all, last.
    pub fn verify_mixed(&self, table: &ProgramTable, members: &[Member], shapes: &ZkShapes) -> bool {
        let Some(h_out) = table.chain([F192::ZERO; 2], members) else {
            return false;
        };
        self.verify_root(table.guests(shapes), table.digest, h_out, |claim| table.holds(claim))
    }
}

#[cfg(test)]
mod tests;
