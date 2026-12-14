//! The public structure of a run, which the verifier rebuilds from the program and the announced sizes: the bus blocks
//! and the stack's placements, over the verifier's column numbering, and the prover's witness (`build`).

use super::*;
pub use crate::witness::StackShape;
use verifier::Placement;
use verifier::layout::{
    GLOBAL_COLUMN_BASES, KeccakColumn, N_COLUMNS, OP_KECCAK, TABLE_WIDTHS, keccak_column, stacked_placements,
    table_log_heights,
};

// The program is public: it rides the bytecode blocks as `Coord::Public`, and only its execution counts are committed.
/// The Keccak reduction's committed states `q_keccak`, `2^(SLOT_LOG + τ)` words for `2^τ` steps: the one copy of the
/// `KECCAK` input lanes, whose columns are virtual ([`keccak_column`]).
pub use verifier::layout::QKECCAK;

// `q_keccak`'s slots as the verifier counts them: the committed states', then a spare one per riding column.
const _: () = {
    use verifier::layout::{QKECCAK_SLOTS, QKECCAK_SPARE};
    assert!(crate::keccak::SLOTS == QKECCAK_SLOTS && 1 << crate::keccak::SLOT_LOG == QKECCAK_SLOTS + QKECCAK_SPARE);
};

/// Offset a table's local flush coordinates to global column indices.
fn offset_coords(base: usize, coords: Vec<Coord>) -> Vec<Coord> {
    coords.into_iter().map(|c| offset_coord(base, c)).collect()
}

fn offset_coord(base: usize, c: Coord) -> Coord {
    match c {
        Coord::Col(i) => Coord::Col(base + i),
        Coord::GCol(i, k) => Coord::GCol(base + i, k),
        Coord::Prod(i, j, k) => Coord::Prod(base + i, base + j, k),
        Coord::Sum(cs) => Coord::Sum(offset_coords(base, cs)),
        other => other,
    }
}

/// The public proof structure: everything the verifier reconstructs from the program and the announced sizes, with no
/// witness values. The flush blocks reference columns by index ([`crate::leaf::Coord`]).
pub struct Layout {
    pub push: Vec<Block>,
    pub pull: Vec<Block>,
    /// Count channel: read-count columns whose product must be nonzero (§sec:memchan).
    pub count: Vec<Block>,
    /// Each column's placement in the stacked witness, `None` for a column with no block of its own
    /// ([`keccak_column`]); from the columns' log sizes alone, so reconstructable by the verifier.
    pub placements: Vec<Option<Placement>>,
    /// The stacked witness's shape: its announced `2^mu` size, plus how many lane
    /// blocks of it the prover actually commits (see [`StackShape`]).
    pub shape: StackShape,
    pub taus: [usize; tables::N_TABLES],
    /// Rows per table the program executed, at most `2^taus[t]`: the rest are padding
    /// rows (§sec:e2e-pad).
    pub rows: [usize; tables::N_TABLES],
}

impl Layout {
    /// Each committed column's log size, in column order: the plain stack's blocks, which a zk stack moves around its
    /// uniform lanes (`verifier::zk::zk_stack`). The verifier's are its layout's `blocks`, the same sizes.
    pub(crate) fn zk_blocks(&self) -> Vec<usize> {
        self.placements
            .iter()
            .flatten()
            .map(|placement| placement.variables)
            .collect()
    }

    /// Words of the committed columns, before the stack's pad to a power of two.
    pub(crate) fn committed_size(&self) -> usize {
        self.placements.iter().flatten().map(|p| 1usize << p.variables).sum()
    }

    /// Where the stacked column `col` sits: its first word and its log size.
    pub(crate) fn window(&self, col: usize) -> (usize, usize) {
        let p = self.placements[col].expect("the stack holds the column");
        (p.index as usize, p.variables)
    }
}

/// The prover's witness: the stacked multilinear `q`, which holds every committed
/// column at its placed offset, plus the public [`Layout`] (and the sizes needed to
/// announce it).
pub(crate) struct Witness {
    pub(crate) q: Vec<F64>,
    /// The virtual KECCAK columns' values ([`KeccakColumn::is_virtual`]) as `(global column index, values)`. They carry
    /// data for the bus but are not committed, so they are not in `q`.
    pub(crate) virt: Vec<(usize, Vec<F64>)>,
    pub(crate) layout: Layout,
    /// What the Keccak reduction needs beside `q`, which holds the states it rebuilds its witness from.
    pub(crate) keccak_reduction: crate::keccak::Reduction,
}

impl Witness {
    /// One read-only view per column, in global column order: the window into the
    /// stack for a committed column or a KECCAK input lane (its slot of `q_keccak`),
    /// the private buffer for a virtual column.
    pub(crate) fn columns(&self) -> Vec<&[F64]> {
        let (q_keccak, _) = self.layout.window(QKECCAK);
        let steps = 1 << self.layout.taus[OP_KECCAK];
        let mut cols: Vec<&[F64]> = self
            .layout
            .placements
            .iter()
            .enumerate()
            .map(|(i, p)| match (keccak_column(i), p) {
                (Some(KeccakColumn::Slot(slot)), _) => &self.q[q_keccak + slot * steps..][..steps],
                (_, None) => &[][..],
                (_, Some(p)) => &self.q[p.index as usize..][..1 << p.variables],
            })
            .collect();
        for (i, buf) in &self.virt {
            cols[*i] = buf;
        }
        cols
    }
}

/// The public [`Layout`] of a run of a `2^log_bytecode`-instruction program with `2^log_mem` cells of memory and `rows`
/// rows in each table. The flush blocks reference columns only by index and the program only through its public
/// columns ([`Coord::Public`]), so this needs no committed witness: prover and verifier reconstruct the same structure.
pub fn layout_of(log_bytecode: usize, log_mem: usize, rows: [usize; tables::N_TABLES]) -> Layout {
    let heights = table_log_heights(&rows.map(|rows| rows as u64));
    let taus: [usize; tables::N_TABLES] = std::array::from_fn(|t| heights[t]);
    debug_assert_eq!(
        taus[OP_KECCAK],
        crate::keccak::n_steps_log(rows[OP_KECCAK]),
        "the KECCAK table is the Keccak reduction's batch"
    );
    let bytecode_size = 1 << log_bytecode;

    // Derived boundary: the run starts at (pc,fp) = (0,0) and, by convention, the
    // final pc is the bytecode's last cell g^{B-1} (the compiler emits a halt jump
    // there), with fp returned to 0. All public, no trace needed.
    let final_pc = (bytecode_size - 1) as u32;

    let one = F64::ONE;

    // ---- bus blocks ----
    use Coord::{Col, Const, Index, Public};

    let mut push: Vec<Block> = Vec::new();
    let mut pull: Vec<Block> = Vec::new();

    // Shared blocks (cross-instruction infra, not owned by any single table).
    // boundary state.
    push.push(Block::full(0, vec![Const(SEP_STATE), Const(one), Const(one)]));
    pull.push(Block::full(
        0,
        vec![Const(SEP_STATE), Const(g_pow(final_pc as usize)), Const(one)],
    ));
    // memory seed + finalize (every address real, no padding). The value is the
    // full three-limb 192-bit word.
    let memory = [Col(MEMORY_0), Col(MEMORY_1), Col(MEMORY_2)];
    push.push(Block::full(
        log_mem,
        [vec![Const(SEP_MEM), Index, Const(one)], memory.to_vec()].concat(),
    ));
    pull.push(Block::full(
        log_mem,
        [vec![Const(SEP_MEM), Index, Col(MEMORY_FINAL_COUNTERS)], memory.to_vec()].concat(),
    ));
    // bytecode seed + finalize (program columns are public; padding entries
    // self-cancel at count 1, so the whole 2^log_bytecode is "real").
    let bytecode_block = |count: Coord| {
        // Each later slot is the stacked bytecode's column of that slot.
        let mut coords = vec![Const(SEP_BYTECODE), Index, count];
        coords.extend((coords.len()..1 << verifier::layout::BUS_BITS).map(Public));
        Block::full(log_bytecode, coords)
    };
    push.push(bytecode_block(Const(one)));
    pull.push(bytecode_block(Col(BYTECODE_FINAL_COUNTERS)));

    // Per-table blocks: each table declares its flushes and read-count columns in
    // local indices; offset them to the table's global columns.
    let mut count_blocks: Vec<Block> = Vec::new();
    for (t, table) in tables::tables().iter().enumerate() {
        let base = GLOBAL_COLUMN_BASES[t];
        let padding = table.padding();
        let table_block = |coords: Vec<Coord>| Block {
            kappa: taus[t],
            rows: rows[t],
            padding: coords.iter().map(|c| crate::leaf::coord_at(c, &padding)).collect(),
            coords: offset_coords(base, coords),
            owner: Some(t),
        };
        let mut fb = FlushBuilder::new();
        table.flushes(&mut fb);
        push.extend(fb.push.into_iter().map(table_block));
        pull.extend(fb.pull.into_iter().map(table_block));
        count_blocks.extend(table.count_columns().map(|c| table_block(vec![Col(c)])));
    }

    let (placements, mu, n_lanes) = stacked_placements(log_mem, log_bytecode, &taus);
    let shape = StackShape { mu, n_lanes };
    Layout {
        push,
        pull,
        count: count_blocks,
        placements,
        shape,
        taus,
        rows,
    }
}

/// The witness of a run: every committed column written straight into its window of the stack, at the heights the
/// layout `l` fixes.
pub(crate) fn build(program: &Program, exec: &Execution, l: Layout) -> Witness {
    let (tr, cells) = (&exec.trace, exec.mem.len());
    // Every pc, frame base, access count and frame offset a fill writes is a `g`-power below this.
    let gpow = primitives::field::g_powers(exec.mem_used.max(program.prog.len()).max(tr.counts));

    let mut q = parallel::filled(l.shape.committed_len(), F64::ZERO);
    let mut windows = witness::split_stack(&mut q, &l.placements);
    // A virtual column is in neither the stack nor `q_keccak`, but the bus reads it: it has a buffer of its own.
    let steps = 1 << l.taus[OP_KECCAK];
    let mut virt: Vec<(usize, Vec<F64>)> = (0..N_COLUMNS)
        .filter(|&i| keccak_column(i).is_some_and(KeccakColumn::is_virtual))
        .map(|i| (i, vec![F64::ZERO; steps]))
        .collect();
    for (i, buf) in virt.iter_mut() {
        windows[*i] = buf;
    }
    // `q_keccak`'s window is the committed states, then a spare slot per KECCAK column riding there.
    let (states, spare) = std::mem::take(&mut windows[QKECCAK]).split_at_mut(crate::keccak::SLOTS * steps);
    windows[QKECCAK] = states;
    for (k, window) in spare.chunks_exact_mut(steps).enumerate() {
        windows[GLOBAL_COLUMN_BASES[OP_KECCAK] + verifier::layout::spare_local(k)] = window;
    }

    crate::stage!("Fill columns", || {
        for (t, table) in tables::tables().iter().enumerate() {
            let (base, n) = (GLOBAL_COLUMN_BASES[t], TABLE_WIDTHS[t]);
            let ctx = FillCtx::new(tr, &exec.mem, &gpow, &program.prog, 1 << l.taus[t], table.padding());
            table.fill(&ctx, &mut windows[base..base + n]);
        }
        // The shared columns, from one pass over the image: each cell's three limbs and final count `g^{A[i]}`, then
        // each pc's final count.
        const _: () = assert!(NUM_GLOBAL_COLUMNS == 6, "a new shared column needs a fill here");
        const CHUNK: usize = 1 << 12;
        let columns = windows
            .get_disjoint_mut([MEMORY_0, MEMORY_1, MEMORY_2, MEMORY_FINAL_COUNTERS])
            .unwrap()
            .map(|w| &mut **w);
        assert!(
            columns.iter().all(|w| w.len() == cells),
            "a memory column spans the image"
        );
        parallel::map_reduce_chunks_mut(
            columns,
            [CHUNK; 4],
            || (),
            |_, task, [c0, c1, c2, count]| {
                for j in 0..count.len() {
                    let cell = exec.mem.cell(task * CHUNK + j);
                    [c0[j], c1[j], c2[j]] = cell.word.to_limbs().map(F64);
                    count[j] = gpow[cell.count as usize];
                }
            },
            |_, _| (),
        );
        parallel::fill(windows[BYTECODE_FINAL_COUNTERS], |i| {
            gpow[tr.bytecode_count[i] as usize]
        });
    });
    // The committed Keccak states, step `j` the `j`-th KECCAK row, its input the run's.
    let keccak_reduction = crate::stage!("Build q_keccak", || {
        crate::keccak::place(&tr.keccak_inputs, windows[QKECCAK])
    });
    drop(windows);
    Witness {
        q,
        virt,
        layout: l,
        keccak_reduction,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use verifier::layout::{BUS_BITS, build_layout};

    /// The verifier's copy of a program of `2^log_bytecode` instructions, each one `XOR`: only its size matters here.
    fn bytecode(log_bytecode: usize) -> verifier::Bytecode {
        // Slot-major: slot `s` of every instruction, then slot `s + 1`; the opcode is slot 3.
        let n = 1 << log_bytecode;
        let mut stacked = vec![0u64; n << BUS_BITS];
        stacked[3 * n..4 * n].fill(crate::tables::OP_XOR.0);
        verifier::Bytecode::new(&stacked).expect("a program of XORs")
    }

    /// The prover lays out its zk stack from its own placements (`Layout::zk_blocks`) and `shape.mu`, the verifier
    /// from its layout's `blocks` and `stack_log`. At random sizes, for key vectors from a few words to more than any
    /// stack holds, and at every rate, the two give the same zk stack, or both none, and agree on every committed
    /// column's place. Many cases grow the stack past its size for the fewest keys, and the largest key vector fits
    /// no stack.
    #[test]
    fn the_prover_and_the_verifier_lay_out_one_zk_stack() {
        let mut rng = StdRng::seed_from_u64(0x2b1c);
        let (mut grown, mut refused) = (0, 0);
        for case in 0..300 {
            let log_bytecode = rng.random_range(0..=10);
            let log_mem = rng.random_range(1..=20);
            let rows: [usize; tables::N_TABLES] = std::array::from_fn(|_| {
                let log = rng.random_range(0..=18);
                rng.random_range(0..=1usize << log)
            });
            let prover = layout_of(log_bytecode, log_mem, rows);
            let bytecode = bytecode(log_bytecode);
            let announced: Vec<u64> = rows.iter().map(|&r| r as u64).collect();
            let verifier = build_layout(&bytecode, log_mem as u64, &announced).expect("valid sizes");
            assert_eq!(prover.shape.mu, verifier.stack_log, "case {case}: the plain stack");
            assert_eq!(prover.zk_blocks(), verifier.blocks, "case {case}: the plain blocks");
            let plain_lanes = prover.shape.mu - verifier::INITIAL_FOLDING_FACTOR;
            for key_words in [
                2,
                5000,
                1 << plain_lanes,
                3 << plain_lanes,
                9 << plain_lanes,
                20 << plain_lanes,
                1 << 30,
            ] {
                for log_inv_rate in 1..=4 {
                    let ours = verifier::zk::zk_stack(&prover.zk_blocks(), prover.shape.mu, key_words, log_inv_rate);
                    let theirs = verifier::zk::zk_stack(&verifier.blocks, verifier.stack_log, key_words, log_inv_rate);
                    assert_eq!(ours, theirs, "case {case}, {key_words} key words, rate {log_inv_rate}");
                    let Some(stack) = ours else {
                        refused += 1;
                        continue;
                    };
                    let least = verifier::zk::zk_stack(&verifier.blocks, verifier.stack_log, 2, log_inv_rate);
                    if least.is_some_and(|least| stack.stack_log > least.stack_log) {
                        grown += 1;
                    }
                    for (column, placement) in prover.placements.iter().enumerate() {
                        let Some(placement) = placement else {
                            continue;
                        };
                        let theirs = verifier.placements[column].expect("a committed column");
                        assert_eq!((placement.variables, placement.index), (theirs.variables, theirs.index));
                        assert!(
                            stack.physical(placement.index) + (1 << placement.variables) <= stack.keys_offset as u64
                                || stack.physical(placement.index) >= (stack.keys_offset + key_words) as u64,
                            "case {case}: column {column} clear of the keys"
                        );
                    }
                }
            }
        }
        assert!(grown > 0 && refused > 0, "{grown} grown, {refused} refused");
    }
}
