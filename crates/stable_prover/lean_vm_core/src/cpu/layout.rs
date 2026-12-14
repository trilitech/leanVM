//! The public structure of a run, which the verifier rebuilds from the program and the announced sizes: the bus blocks
//! and the stack's placements, over the verifier's column numbering, and the prover's witness (`build`).

use super::*;
pub use crate::witness::StackShape;
use verifier::layout::{GLOBAL_COLUMN_BASES, TABLE_WIDTHS};

// The program is public: it rides the bytecode blocks as `Coord::Public`, and only its execution counts are committed.
/// The Keccak reduction's committed states `q_keccak`, `2^(SLOT_LOG + τ)` words for `2^τ` steps: the one copy of the
/// `KECCAK` input lanes, whose columns are virtual ([`keccak_value`]).
pub use verifier::layout::QKECCAK;

/// Every column, the shared ones then each table's, at [`GLOBAL_COLUMN_BASES`].
pub(crate) const N_COLUMNS: usize = GLOBAL_COLUMN_BASES[tables::N_TABLES - 1] + TABLE_WIDTHS[tables::N_TABLES - 1];

/// A KECCAK column with no placement of its own: one that `q_keccak` carries, or a virtual one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeccakLane {
    /// A column whose words are `q_keccak`'s slot `s`, so a claim on it is a claim on that slot: an input lane
    /// (slot = lane), or one of the columns riding the spare slots ([`verifier::layout::qkeccak_slot`]).
    Slot(usize),
    /// A column with no words in the commitment: an output word (`verifier::keccak::output_words`) or an input word
    /// (`verifier::keccak::input_words`), whose claims the Keccak reduction takes on.
    Virtual,
}

impl KeccakLane {
    pub fn is_virtual(self) -> bool {
        self == Self::Virtual
    }
}

/// The global column `col` as a KECCAK column with no placement of its own, if it is one.
pub fn keccak_value(col: usize) -> Option<KeccakLane> {
    if let Some(slot) = verifier::layout::qkeccak_slot(col) {
        return Some(KeccakLane::Slot(slot));
    }
    use verifier::layout::{KECCAK_CNT, KECCAK_OUT};
    let local = col.checked_sub(GLOBAL_COLUMN_BASES[verifier::layout::OP_KECCAK])?;
    (KECCAK_OUT..KECCAK_CNT).contains(&local).then_some(KeccakLane::Virtual)
}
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
    /// Per-column placement (offset + n_vars) in the stacked witness; from the
    /// columns' log-sizes alone, so reconstructable by the verifier.
    pub placements: Vec<witness::Placement>,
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
        (self.placements.iter())
            .filter(|placement| !placement.is_virtual())
            .map(|placement| placement.n_vars)
            .collect()
    }

    /// Words of the committed columns, before the stack's pad to a power of two.
    pub(crate) fn committed_size(&self) -> usize {
        (self.placements.iter())
            .filter(|p| !p.is_virtual())
            .map(|p| 1usize << p.n_vars)
            .sum()
    }
}

/// The prover's witness: the stacked multilinear `q`, which holds every committed
/// column at its placed offset, plus the public [`Layout`] (and the sizes needed to
/// announce it).
pub(crate) struct Witness {
    pub(crate) q: Vec<F64>,
    /// The virtual KECCAK columns' values ([`KeccakLane::is_virtual`]) as `(global column index, values)`. They carry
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
        let q_keccak = self.layout.placements[QKECCAK].offset;
        let steps = 1 << self.layout.taus[verifier::layout::OP_KECCAK];
        let mut cols: Vec<&[F64]> = self
            .layout
            .placements
            .iter()
            .enumerate()
            .map(|(i, p)| match keccak_value(i) {
                Some(KeccakLane::Slot(slot)) => &self.q[q_keccak + slot * steps..][..steps],
                _ if p.is_virtual() => &[][..],
                _ => &self.q[p.offset..][..1 << p.n_vars],
            })
            .collect();
        for (i, buf) in &self.virt {
            cols[*i] = buf;
        }
        cols
    }
}

/// The committed columns' kappa sources, for the recursion guest's in-circuit certification of the stacked size
/// `m = max(log2_ceil(Σ 2^kappa), MIN_STACKED_LOG)`. Per committed column `Some((source, adj))`, with
/// `kappa = value(source) + adj`: source 0 is the constant 0 (the bytecode's count column takes
/// `adj = log_bytecode`), source 1 is `log_mem`, and source `2 + t` is `tau_t`. `None` marks a virtual column, never
/// committed. `col_kappas` is derived from this, so the two cannot drift apart.
pub fn col_kappa_sources(log_bytecode: usize) -> Vec<Option<(usize, usize)>> {
    let mut k = vec![Some((0usize, 0usize)); N_COLUMNS];
    k[MEMORY_0] = Some((1, 0));
    k[MEMORY_1] = Some((1, 0));
    k[MEMORY_FINAL_COUNTERS] = Some((1, 0));
    k[BYTECODE_FINAL_COUNTERS] = Some((0, log_bytecode));
    // `q_keccak` is `2^(SLOT_LOG + n_steps_log)` words, and the KECCAK table is `2^n_steps_log` rows.
    k[QKECCAK] = Some((2 + verifier::layout::OP_KECCAK, crate::keccak::SLOT_LOG));
    for t in 0..tables::N_TABLES {
        let base = GLOBAL_COLUMN_BASES[t];
        k[base..base + TABLE_WIDTHS[t]].fill(Some((2 + t, 0)));
    }
    // The columns `q_keccak` carries are not committed on their own: it holds the input lanes and the KECCAK columns
    // riding its spare slots, whose claims route to those slots (`slot_claim`). Nor are the virtual ones.
    for (col, k) in k.iter_mut().enumerate() {
        if keccak_value(col).is_some() {
            *k = None;
        }
    }
    k
}

/// The bus blocks' kappa sources, as [`col_kappa_sources`] numbers them, flattened in side order (push, pull,
/// count) as [`layout_of`] builds the blocks: for the recursion guest's in-circuit pin of every hinted block kappa.
pub fn block_kappa_sources(log_bytecode: usize) -> Vec<(usize, usize)> {
    let mut push = vec![(0, 0), (1, 0), (0, log_bytecode)];
    let mut pull = vec![(0, 0), (1, 0), (0, log_bytecode)];
    let mut count = Vec::new();
    for (t, table) in tables::tables().iter().enumerate() {
        let mut fb = tables::FlushBuilder::new();
        table.flushes(&mut fb);
        push.extend(std::iter::repeat_n((2 + t, 0), fb.push.len()));
        pull.extend(std::iter::repeat_n((2 + t, 0), fb.pull.len()));
        count.extend(std::iter::repeat_n((2 + t, 0), table.count_columns().len()));
    }
    push.extend(pull);
    push.extend(count);
    push
}

/// Each column's log size (`kappa`): [`col_kappa_sources`] at the announced sizes, `None` for a virtual column.
/// Depends only on the public sizes, so the verifier can reconstruct the placements.
fn col_kappas(log_mem: usize, log_bytecode: usize, taus: [usize; tables::N_TABLES]) -> Vec<Option<usize>> {
    let mut values = vec![0usize, log_mem];
    values.extend(taus);
    col_kappa_sources(log_bytecode)
        .iter()
        .map(|s| s.map(|(source, adj)| values[source] + adj))
        .collect()
}

/// The public [`Layout`] of a run of a `2^log_bytecode`-instruction program with `2^log_mem` cells of memory and `rows`
/// rows in each table. The flush blocks reference columns only by index and the program only through its public
/// columns ([`Coord::Public`]), so this needs no committed witness: prover and verifier reconstruct the same structure.
pub fn layout_of(log_bytecode: usize, log_mem: usize, rows: [usize; tables::N_TABLES]) -> Layout {
    let taus = table_logs(rows);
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
    // full two-limb 128-bit word.
    push.push(Block::full(
        log_mem,
        vec![Const(SEP_MEM), Index, Const(one), Col(MEMORY_0), Col(MEMORY_1)],
    ));
    pull.push(Block::full(
        log_mem,
        vec![
            Const(SEP_MEM),
            Index,
            Col(MEMORY_FINAL_COUNTERS),
            Col(MEMORY_0),
            Col(MEMORY_1),
        ],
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

    let (placements, shape) = witness::placements_of(&col_kappas(log_mem, log_bytecode, taus));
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

/// Every table's log height: the least that holds its rows, at least its floor.
pub(crate) fn table_logs(rows: [usize; tables::N_TABLES]) -> [usize; tables::N_TABLES] {
    let taus = std::array::from_fn(|t| crate::log2_ceil_usize(rows[t]).max(tables::TABLE_LOG_FLOORS[t]));
    debug_assert_eq!(
        taus[verifier::layout::OP_KECCAK],
        crate::keccak::n_steps_log(rows[verifier::layout::OP_KECCAK]),
        "the KECCAK table is the Keccak reduction's batch"
    );
    taus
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
    let steps = 1 << l.taus[verifier::layout::OP_KECCAK];
    let mut virt: Vec<(usize, Vec<F64>)> = (0..N_COLUMNS)
        .filter(|&i| keccak_value(i).is_some_and(KeccakLane::is_virtual))
        .map(|i| (i, vec![F64::ZERO; steps]))
        .collect();
    for (i, buf) in virt.iter_mut() {
        windows[*i] = buf;
    }
    // `q_keccak`'s window is the committed states, then a spare slot per KECCAK column riding there.
    let (states, spare) = std::mem::take(&mut windows[QKECCAK]).split_at_mut(crate::keccak::SLOTS * steps);
    windows[QKECCAK] = states;
    for (k, window) in spare.chunks_exact_mut(steps).enumerate() {
        windows[GLOBAL_COLUMN_BASES[verifier::layout::OP_KECCAK] + verifier::layout::spare_local(k)] = window;
    }

    crate::stage!("Fill columns", || {
        for (t, table) in tables::tables().iter().enumerate() {
            let (base, n) = (GLOBAL_COLUMN_BASES[t], TABLE_WIDTHS[t]);
            let ctx = FillCtx::new(tr, &exec.mem, &gpow, &program.prog, 1 << l.taus[t], table.padding());
            table.fill(&ctx, &mut windows[base..base + n]);
        }
        // The shared columns, from one pass over the image: each cell's two limbs and final count `g^{A[i]}`, then each
        // pc's final count.
        const _: () = assert!(NUM_GLOBAL_COLUMNS == 5, "a new shared column needs a fill here");
        const CHUNK: usize = 1 << 12;
        let [lo, hi, count] = windows
            .get_disjoint_mut([MEMORY_0, MEMORY_1, MEMORY_FINAL_COUNTERS])
            .unwrap();
        assert!(
            [&lo, &hi, &count].iter().all(|w| w.len() == cells),
            "a memory column spans the image"
        );
        parallel::map_reduce_chunks_mut(
            [&mut **lo, &mut **hi, &mut **count],
            [CHUNK; 3],
            || (),
            |_, task, [lo, hi, count]| {
                for (j, ((lo, hi), count)) in lo.iter_mut().zip(hi.iter_mut()).zip(count.iter_mut()).enumerate() {
                    let cell = exec.mem.cell(task * CHUNK + j);
                    (*lo, *hi, *count) = (F64(cell.word.c0), F64(cell.word.c1), gpow[cell.count as usize]);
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
                        if placement.is_virtual() {
                            continue;
                        }
                        let theirs = verifier.placements[column].expect("a committed column");
                        assert_eq!(
                            (placement.n_vars, placement.offset as u64),
                            (theirs.variables, theirs.index)
                        );
                        assert!(
                            stack.physical(placement.offset as u64) + (1 << placement.n_vars)
                                <= stack.keys_offset as u64
                                || stack.physical(placement.offset as u64) >= (stack.keys_offset + key_words) as u64,
                            "case {case}: column {column} clear of the keys"
                        );
                    }
                }
            }
        }
        assert!(grown > 0 && refused > 0, "{grown} grown, {refused} refused");
    }
}
