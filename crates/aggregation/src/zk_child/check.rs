//! The zk child's rows against the native verifier's, row by row (`doc/zk-aggregation.md`, section 6): for tests here
//! and in programs whose zk-mode proofs a zk leaf aggregates. Not a verification.

use super::ZkShapes;
use crate::tree::{kbc_of, leaf_witness_zk, zk_guests, zk_iv};
use isa::{Program, Prover};
use lean_vm_core::cpu::{execute, from_scalar, public_input_bytes};
use primitives::field::F128;
use verifier::E;

/// Cells a guest row takes: `c_a, l_a, c_b, l_b, c_c, l_c` (`ZK_ROW`).
const ROW: usize = 6;

/// The ring switch's rows, which hold their squares' auxiliary parts alone (`ring_rows_zk`): `ZK_RING_ROWS`.
const RING_ROWS: usize = verifier::layout::K_BITS - 1;

/// What [`rows_agree`] compared.
#[derive(Clone, Copy, Debug)]
pub struct RowReport {
    /// The record's rows, each compared on its three sides with the model's and with the guest's.
    pub rows: usize,
    /// Of those, the ring switch's, whose guest operands are compared in the form the guest stores them.
    pub ring_rows: usize,
    /// The zk leaf's cycles over the one child.
    pub cycles: usize,
}

fn cells(row: &[(E, E); 3]) -> [F128; ROW] {
    let [(ca, la), (cb, lb), (cc, lc)] = *row;
    [ca, la, cb, lb, cc, lc].map(from_scalar)
}

/// Whether a zk leaf over one zk-mode proof of `program` makes, row for row, the rows of the native verifier: the
/// guest-shaped model's (`verifier::zk::guest`), the record's (`verify_execution_zk`'s recorder, each side evaluated
/// at the opening's point), and the guest's own, read from the leaf's memory after it ran and accepted. Every row's
/// six cells must be the model's and the record's, but the ring switch's: a ring row stores the operands `sq_(j-1)`,
/// the record's `t_j` less the `B_(63-j)` the row fold adds back (section 4.3), so there each operand must be the
/// previous row's product (zero for the first) and the product must be the record's.
pub fn rows_agree<P: Prover>(
    program: &Program,
    public_input: &[F128; 2],
    proof: &[u8],
    shapes: &ZkShapes,
) -> Result<RowReport, String> {
    let bytes = public_input_bytes(public_input);
    let bytecode = program.bytecode();
    let summary = verifier::verify_execution_zk(bytecode, &bytes, proof).map_err(|e| format!("the proof: {e}"))?;
    let value = bytecode
        .evaluate(&summary.bytecode_point)
        .map_err(|e| format!("the bytecode: {e}"))?;
    let (model, record) = verifier::zk::guest::check::rows(bytecode, &bytes, proof, value)
        .map_err(|e| format!("the model refuses: {e}"))?;
    if model.len() != record.len() {
        return Err(format!("{} model rows, {} record rows", model.len(), record.len()));
    }
    if let Some(at) = (0..model.len()).find(|&i| model[i] != record[i]) {
        return Err(format!("row {at}: the model's is not the record's"));
    }

    let guests = zk_guests(kbc_of(program), shapes);
    let (leaf, hints) = leaf_witness_zk::<P>(program, [F128::ZERO; 2], &[(*public_input, proof.to_vec())], shapes)
        .map_err(|e| format!("the leaf's witness: {e:?}"))?;
    let statement = leaf.statement(guests, zk_iv(program));
    let execution = execute(&guests.leaf, &hints.0, statement).map_err(|e| format!("the leaf refuses: {e}"))?;
    if !execution.unconstrained_reads.is_empty() {
        return Err("the leaf reads unwritten cells".into());
    }

    // The guest's rows run: the one place the record's first row's six cells lie, in order.
    let mem = &execution.mem;
    let first = cells(&record[0]);
    let at: Vec<usize> = (0..mem.len().saturating_sub(ROW))
        .filter(|&i| (0..ROW).all(|k| mem.word(i + k) == first[k]))
        .collect();
    let [base] = at[..] else {
        return Err(format!("the first row's cells lie at {} places", at.len()));
    };
    let n = record.len();
    let ring = n - 1 - RING_ROWS..n - 1;
    for (i, row) in record.iter().enumerate() {
        let guest: [F128; ROW] = std::array::from_fn(|k| mem.word(base + ROW * i + k));
        let want = cells(row);
        let ok = if ring.contains(&i) {
            let operand = if i == ring.start {
                [F128::ZERO; 2]
            } else {
                let previous = cells(&record[i - 1]);
                [previous[4], previous[5]]
            };
            guest[..2] == operand && guest[2..4] == operand && guest[4..] == want[4..]
        } else {
            guest == want
        };
        if !ok {
            return Err(format!("row {i} of {n}: the guest's is not the record's"));
        }
    }
    Ok(RowReport {
        rows: n,
        ring_rows: RING_ROWS,
        cycles: execution.cycles,
    })
}

/// The entry a zk-mode proof of `program` names, checked against the native verifier on that proof: the announcement
/// is one of `shapes`' entries, the zk stack the native verifier laid out to verify it is the entry's, and so are the
/// committed columns' offsets laid out for the program's own bytecode. The entry is baked from the announcement and
/// the bytecode's size alone (an all-zero bytecode of that size): this shows that nothing else of the program enters.
pub fn entry_is_native(
    program: &Program,
    public_input: &[F128; 2],
    proof: &[u8],
    shapes: &ZkShapes,
) -> Result<super::ZkChild, String> {
    let child = super::ZkChild::announced(program, public_input, proof).map_err(|e| format!("the proof: {e:?}"))?;
    if !shapes.children.contains(&child) {
        return Err(format!("no entry for {child:?}"));
    }
    let (stack, offsets) = child.zk_stack().ok_or("the entry has no zk stack")?;
    let bytes = public_input_bytes(public_input);
    let (_, layout) = verifier::zk::guest::hints_and_layout(program.bytecode(), &bytes, proof, None)
        .map_err(|e| format!("the model: {e}"))?;
    if layout.stack.as_ref() != Some(&stack) {
        return Err("the native verifier's zk stack is not the entry's".into());
    }
    if child.zk_stack_on(program.bytecode()) != Some((stack, offsets)) {
        return Err("the program's own layout is not the entry's".into());
    }
    Ok(child)
}
