//! The child shapes a guest admits, baked with their zk stacks' lane maps, and a child's witness for `verify_sub_zk`.
//!
//! A zk stack moves the plain stack's lanes around the key block and the uniform lanes (`verifier::zk::zk_stack`).
//! The guest does not run that placement: every admitted shape is an entry of a table baked here from the native
//! [`verifier::zk::zk_stack`], keyed by the words a proof of that shape announces (the memory's log size, each
//! table's rows, the rate, the record's counts). A child names its entry, and is refused unless its announcement is
//! that entry's key word for word.

use super::{ZkShape, ZkShapes, ints, list};
use crate::cells::count;
use crate::child::block_group_order;
use crate::error::AggregateError;
use crate::hints::SubHints;
use isa::Program;
use lean_vm_core::cpu::{from_scalar, layout_of};
use primitives::field::F128;
use std::collections::BTreeMap;
use verifier::MIN_LOG_INV_RATE;
use verifier::layout::{BUS_BITS, N_TABLES, build_layout};
use verifier::zk::ZkStack;
use verifier::zk::outer::KeyShape;

/// The words a zk-mode proof of a stack of this shape announces, and the program's bytecode size.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ZkChild {
    /// `log_2` of the program's instructions.
    pub kbc: usize,
    pub log_memory: usize,
    pub table_rows: [u64; N_TABLES],
    pub log_inv_rate: usize,
    /// The record's counts: hidden scalars, auxiliary values, rows.
    pub counts: [usize; 3],
}

impl ZkChild {
    /// What a zk-mode proof of `program` on `public_input` announces, the proof verified. A leaf admits the proof
    /// iff this is one of its entries.
    pub fn announced(program: &Program, public_input: &[F128; 2], proof: &[u8]) -> Result<Self, AggregateError> {
        let bytes = lean_vm_core::cpu::public_input_bytes(public_input);
        let summary = verifier::verify_execution_zk(program.bytecode(), &bytes, proof)
            .map_err(|_| AggregateError::InvalidChild)?;
        let (_, layout) = verifier::zk::guest::hints_and_layout(program.bytecode(), &bytes, proof, None)
            .map_err(|_| AggregateError::InvalidChild)?;
        Ok(ZkChild {
            kbc: crate::tree::kbc_of(program),
            log_memory: summary.log_memory,
            table_rows: summary
                .table_rows
                .try_into()
                .map_err(|_| AggregateError::InvalidChild)?,
            log_inv_rate: summary.log_inv_rate,
            counts: [layout.shape.hidden, layout.shape.aux, layout.shape.rows],
        })
    }
}

/// TzEL's 11 programs at rate 1/16, as their zk proofs announce them (`circuit/examples/zk_agg_cost.rs`,
/// `KIND=shapes RATE=4`): one shape a program, whatever the witness.
pub const TZEL_CHILDREN: [ZkChild; 11] = {
    const fn tx(kbc: usize, log_memory: usize, table_rows: [u64; N_TABLES], counts: [usize; 3]) -> ZkChild {
        ZkChild {
            kbc,
            log_memory,
            table_rows,
            log_inv_rate: 4,
            counts,
        }
    }
    [
        // shield
        tx(15, 13, [666, 822, 2341, 808, 299, 241], [1834, 480, 517]),
        // transfers of 1 to 5 inputs
        tx(14, 13, [841, 1416, 1909, 1067, 331, 302], [1831, 480, 517]),
        tx(14, 14, [1533, 2370, 2572, 1696, 653, 586], [1860, 480, 517]),
        tx(14, 15, [2229, 3326, 3236, 2325, 975, 869], [1898, 486, 523]),
        tx(14, 15, [2930, 4286, 3901, 2954, 1297, 1152], [1927, 486, 523]),
        tx(14, 15, [3636, 5244, 4567, 3583, 1619, 1435], [1927, 486, 523]),
        // unshields of 1 to 5 inputs
        tx(14, 13, [842, 1467, 1899, 1061, 329, 298], [1831, 480, 517]),
        tx(14, 14, [1535, 2421, 2562, 1690, 651, 582], [1860, 480, 517]),
        tx(14, 15, [2231, 3380, 3226, 2319, 973, 865], [1898, 486, 523]),
        tx(14, 15, [2932, 4336, 3891, 2948, 1295, 1148], [1927, 486, 523]),
        tx(14, 15, [3637, 5295, 4557, 3577, 1617, 1431], [1927, 486, 523]),
    ]
};

/// The proof stream's capacity in a zk child (`ZK_STREAM_CAP`), its linear parts' run right past it. TzEL's zk
/// proofs read at most 2664 front scalars at rate 1/16; [`zk_child_hints`] refuses a proof that reads more.
pub(crate) const ZK_STREAM_CAP: usize = 4096;

/// The key table's two eq tables have `2^PHI_BITS` entries each (`ZK_PHI_BITS`): an entry's index is below
/// `2^(2 PHI_BITS)`.
const PHI_BITS: usize = 6;

/// The linear parts' check compares its runs in chunks of `PHI_CHUNK` cells (`ZK_PHI_CHUNK`).
const PHI_CHUNK: usize = 16;

/// The outer Spartan's variables in every admitted shape (`tables::ZK_SPARTAN_L`), so the key vector's first hidden
/// key.
const ZK_KEYS_AT: usize = verifier::zk::outer::DUMMIES + verifier::zk::spartan::mask_len(super::tables::ZK_SPARTAN_L);

impl ZkChild {
    fn shape(&self) -> KeyShape {
        let [hidden, aux, rows] = self.counts;
        KeyShape { hidden, aux, rows }
    }

    /// The key: the announced words, in the proof's order.
    fn key(&self) -> Vec<u64> {
        let [hidden, aux, rows] = self.counts;
        [self.log_memory as u64]
            .into_iter()
            .chain(self.table_rows)
            .chain([self.log_inv_rate as u64, hidden as u64, aux as u64, rows as u64])
            .collect()
    }

    /// The zk stack the native verifier lays out for this shape, and each committed column's offset in it. Of the
    /// program it reads the bytecode's size alone, `kbc`, which a guest is compiled for: the rest is what a proof
    /// announces.
    pub fn zk_stack(&self) -> Option<(ZkStack, Vec<u64>)> {
        self.zk_stack_on(&shape_bytecode(self.kbc))
    }

    /// [`Self::zk_stack`] laid out for `bytecode`, of `2^kbc` instructions.
    pub(crate) fn zk_stack_on(&self, bytecode: &verifier::Bytecode) -> Option<(ZkStack, Vec<u64>)> {
        let layout = build_layout(bytecode, self.log_memory as u64, &self.table_rows).ok()?;
        let stack = verifier::zk::zk_stack(
            &layout.blocks,
            layout.stack_log,
            2 * self.shape().entries(),
            self.log_inv_rate,
        )?;
        // The committed columns, as the guest numbers them (`col_kappa_sources`: the KECCAK words and the columns
        // riding `q_keccak`'s slots are not).
        let committed = lean_vm_core::cpu::col_kappa_sources(self.kbc);
        let offsets = (layout.placements.iter().zip(committed))
            .filter_map(|(p, source)| source.map(|_| p.as_ref().map(|p| stack.physical(p.index))))
            .collect::<Option<_>>()?;
        Some((stack, offsets))
    }
}

/// A bytecode of `2^kbc` instructions, all zero: [`build_layout`] reads its size alone.
fn shape_bytecode(kbc: usize) -> verifier::Bytecode {
    let len = 1usize << (kbc + BUS_BITS);
    let blocks = len / len.min(1 << 14);
    let mut bytes = (len as u64).to_le_bytes().to_vec();
    bytes.extend([0; 32]);
    bytes.extend((blocks as u32).to_le_bytes());
    bytes.extend((0..blocks).flat_map(|_| 0u32.to_le_bytes()));
    verifier::Bytecode::from_prepared(&bytes).expect("an empty bytecode")
}

/// The entries a guest for `2^kbc`-instruction programs bakes: `shapes`' children of that size, in order.
pub(crate) fn entries(kbc: usize, shapes: &ZkShapes) -> Vec<ZkChild> {
    shapes.children.iter().filter(|c| c.kbc == kbc).copied().collect()
}

/// The grinds the hidden section can reach (`verify_bus_zk`, `verify_tables_zk`, `keccak_claims_zk`,
/// `verify_keccak_zk` and every function they call, upstream's included) but the Keccak layers': each must be of zero
/// bits, so it sends no nonce and the hidden run's only clear words are the layers' nonces (`zk_check_phis`, the
/// hidden count). `GKR_Y_LAST_GRIND_BITS` is `gkr_y_grind`'s with `last`, which `gkr_layer_zk` reaches when it differs
/// from `GKR_Y_GRIND_BITS`. `the_hidden_sections_grinds_are_listed` checks the list against the guest's call graph.
pub(crate) const HIDDEN_ZERO_GRINDS: [&str; 10] = [
    "GKR_COMBINER_GRIND_BITS",
    "GKR_Y1_GRIND_BITS",
    "GKR_Y_GRIND_BITS",
    "GKR_Y_LAST_GRIND_BITS",
    "ROUND2_GRIND_BITS",
    "ROUND3_GRIND_BITS",
    "ROUND5_GRIND_BITS",
    "XI_GRIND_BITS",
    "KECCAK_SEG_GRIND_BITS",
    "KECCAK_BETA_GRIND_BITS",
];

/// The Keccak layers' grind, the hidden section's one grind that sends a nonce: one per layer, `KECCAK_DEPTH` of them.
pub(crate) const HIDDEN_NONCE_GRIND: &str = "KECCAK_S_GRIND_BITS";

/// Add the admitted entries (`ZKE_*`) and the whole child's constants to `map`, upstream's and the zk opening's placeholders. With no
/// entry for `kbc`, one whose key no proof announces (rate 0), so that every child is refused.
pub(crate) fn add_zk_child_placeholders(map: &mut BTreeMap<String, String>, kbc: usize, shapes: &ZkShapes) {
    let int = |name: &str| -> usize {
        map.get(&format!("{name}_PLACEHOLDER"))
            .and_then(|v| v.parse().ok())
            .expect(name)
    };
    // `zk_check_phis` takes the Keccak layers' grind nonces for the hidden section's only words that are not
    // hidden: every other grind in it is of zero bits.
    for grind in HIDDEN_ZERO_GRINDS {
        assert_eq!(int(grind), 0, "{grind}: a nonce in the hidden section");
    }
    assert_ne!(int(HIDDEN_NONCE_GRIND), 0, "a Keccak layer's nonce");
    let n_cols = int("N_COMMITTED_COLS");
    // The batch: the ring switch's claim, the pool's (the Keccak words' left out), the OOD claim, the row, mask and
    // group claims; the public input's two lines are the pool's last.
    let n_claims = int("N_CLAIMS");
    assert_eq!(n_claims, int("N_BUS_CLAIMS") + int("N_COL_EVALS") + 2);
    let buffers = ints(map, "CLAIM_POINT_BUF");
    // The Keccak words' claims, which the batch leaves out (upstream's `POINT_BUF_KECCAK_OUT`).
    let keccak_out = 4;
    assert!(crate::guest::GUEST_SOURCE.contains("\nPOINT_BUF_KECCAK_OUT = 4\n"));
    let batched = 1 + buffers.iter().filter(|&&b| b != keccak_out).count() + 1 + verifier::zk::outer::ZK_EXTRA_CLAIMS;
    assert!(batched <= verifier::MAX_STACKED_CLAIMS, "{batched} claims batched");
    let (sizes, rates) = (shapes.sizes(), shapes.rates());
    let min_size = *sizes.start();
    // The column selectors read the point's bits as far as upstream's stack sizes go.
    assert!(int("LIG_MIN_LOG_SIZE") + int("LIG_N_LOG_SIZES") > *sizes.end());
    let mut baked = entries(kbc, shapes);
    let mut stacks: Vec<(u64, u64, Vec<u64>)> = baked
        .iter()
        .map(|child| {
            let (stack, offsets) = child.zk_stack().expect("an admitted shape has a zk stack");
            let shape = child.shape();
            assert!(sizes.contains(&stack.stack_log) && rates.contains(&child.log_inv_rate));
            assert_eq!(offsets.len(), n_cols);
            assert_eq!(
                verifier::zk::spartan::log_rows(shape.n_rows()),
                super::tables::ZK_SPARTAN_L
            );
            assert!(
                shape.entries() <= 1 << (2 * PHI_BITS),
                "an entry's index in two eq tables of PHI_BITS bits"
            );
            assert!(
                ZkShape::new(stack.stack_log, child.log_inv_rate).is_some(),
                "an admitted shape has a zk opening"
            );
            assert_eq!(shape.keys_at(), ZK_KEYS_AT);
            ((stack.stack_log - min_size) as u64, stack.keys_offset as u64, offsets)
        })
        .collect();
    if baked.is_empty() {
        baked.push(ZkChild {
            kbc,
            log_memory: 0,
            table_rows: [0; N_TABLES],
            log_inv_rate: 0,
            counts: [0; 3],
        });
        stacks.push((0, 0, vec![0; n_cols]));
    }
    let mut set = |name: &str, value: String| {
        map.insert(format!("{name}_PLACEHOLDER"), value);
    };
    set("ZK_STREAM_CAP", ZK_STREAM_CAP.to_string());
    set("ZK_PHI_BITS", PHI_BITS.to_string());
    set("ZK_PHI_CHUNK", PHI_CHUNK.to_string());
    set("ZK_KEYS_AT", ZK_KEYS_AT.to_string());
    set("ZKE_N", baked.len().to_string());
    set("ZKE_KEY", list(baked.iter().flat_map(ZkChild::key)));
    set("ZKE_MIDX", list(stacks.iter().map(|s| s.0)));
    set("ZKE_KOFF", list(stacks.iter().map(|s| s.1)));
    set("ZKE_COLS", list(stacks.iter().flat_map(|s| s.2.iter().copied())));
    let each = |f: &dyn Fn(&ZkChild) -> usize| list(baked.iter().map(|c| f(c) as u64));
    let gmv = list(stacks.iter().map(|s| s.0 + min_size as u64));
    let hidden = each(&|c| c.counts[0]);
    let aux = each(&|c| c.counts[1]);
    let rows = each(&|c| c.counts[2]);
    let n_hi = each(&|c| c.shape().entries().div_ceil(1 << PHI_BITS));
    let log_mem = each(&|c| c.log_memory);
    let rate_sel = each(&|c| c.log_inv_rate.saturating_sub(MIN_LOG_INV_RATE));
    set("ZKE_GMV", gmv);
    set("ZKE_HIDDEN", hidden);
    set("ZKE_AUX", aux);
    set("ZKE_ROWS", rows);
    set("ZKE_NHI", n_hi);
    set("ZKE_LOG_MEM", log_mem);
    set("ZKE_RATE_SEL", rate_sel);
}

/// A zk-mode child's witness for `verify_sub_zk`, from its proof and the native guest-shaped walk: the stream and its
/// linear parts' run, the entry it names, the shape's hints, the ring map's roots, the counts' groupings, the
/// segments of the linear parts' check and the opening's Merkle witness. Its deferred bytecode claim's value, `v*`,
/// is the bytecode's at the bus's point. Returns the hints and that point.
pub(crate) fn zk_child_hints(
    bytecode: &verifier::Bytecode,
    public_input: &[u8; 32],
    proof: &[u8],
    shapes: &ZkShapes,
) -> Result<(SubHints, Vec<verifier::E>), AggregateError> {
    use verifier::zk::guest;
    let invalid = |_| AggregateError::InvalidChild;
    let (hints, layout) = guest::hints_and_layout(bytecode, public_input, proof, None).map_err(invalid)?;
    let summary = guest::verify(bytecode, public_input, proof, None, &hints).map_err(invalid)?;
    let value = bytecode.evaluate(&summary.bytecode_point).map_err(invalid)?;
    let kbc = (bytecode.len() >> BUS_BITS).trailing_zeros() as usize;
    let announced = ZkChild {
        kbc,
        log_memory: summary.log_memory,
        table_rows: summary
            .table_rows
            .clone()
            .try_into()
            .map_err(|_| AggregateError::InvalidChild)?,
        log_inv_rate: summary.log_inv_rate,
        counts: [hints.hidden.len(), hints.aux.len(), 0],
    };
    // The rows are the record's: the entry's own count, checked by the guest.
    let entry = entries(kbc, shapes)
        .iter()
        .position(|e| {
            ZkChild {
                counts: [e.counts[0], e.counts[1], 0],
                ..*e
            } == announced
        })
        .ok_or(AggregateError::InvalidChild)?;
    let child = entries(kbc, shapes)[entry];
    let (stack, _) = child.zk_stack().ok_or(AggregateError::InvalidChild)?;
    let scalars = &summary.read.scalars;
    if scalars.len() > ZK_STREAM_CAP {
        return Err(AggregateError::InvalidChild);
    }
    let mut stream: Vec<F128> = scalars.iter().copied().map(from_scalar).collect();
    stream.resize(ZK_STREAM_CAP, F128::ZERO);
    let mut phi = vec![F128::ZERO; ZK_STREAM_CAP];
    for (&at, &l) in layout.hidden.iter().zip(&hints.hidden) {
        phi[at] = from_scalar(l);
    }
    for (j, &l) in hints.aux.iter().enumerate() {
        phi[layout.aux.start + j] = from_scalar(l);
    }
    let rows: [usize; N_TABLES] = std::array::from_fn(|t| child.table_rows[t] as usize);
    let prover_layout = layout_of(kbc, child.log_memory, rows);
    let sides = [prover_layout.push, prover_layout.pull, prover_layout.count];
    let mut out: SubHints = vec![
        ("stream", stream),
        ("zk_phi", phi),
        (
            "zk_child_meta",
            vec![count(entry), count(layout.aux.start), from_scalar(value)],
        ),
        ("table_logs", prover_layout.taus.iter().map(|&t| count(t)).collect()),
        ("zc_tau_max", vec![count(*prover_layout.taus.iter().max().unwrap())]),
        ("block_group_order", block_group_order(kbc, &sides)),
    ];
    out.extend(super::tables::zk_ring_roots(&layout.ring_map));
    let n = child.counts[1];
    let q = (n - 1) / 4;
    out.push(("zk_aux_groups", vec![count(q), count(n - 4 * q - 1)]));
    let rows = child.counts[2];
    let block = 1 << super::tables::FOLD_LO;
    let blocks = rows.div_ceil(block);
    out.push(("zk_fold_blocks", vec![count(blocks), count(block * blocks - rows)]));
    // The linear parts' check: the hidden words' runs between the Keccak layers' nonces, then the auxiliary run.
    let (first, last) = (layout.hidden[0], *layout.hidden.last().unwrap());
    let mut runs = vec![0usize];
    let mut next = first;
    for &at in &layout.hidden {
        if at != next {
            if at != next + 1 {
                return Err(AggregateError::InvalidChild);
            }
            runs.push(0);
        }
        *runs.last_mut().unwrap() += 1;
        next = at + 1;
    }
    debug_assert!(next == last + 1);
    runs.push(hints.aux.len());
    for len in runs {
        out.push(("zk_phi_chunks", vec![count(len / PHI_CHUNK), count(len % PHI_CHUNK)]));
    }
    let shape = ZkShape::new(stack.stack_log, child.log_inv_rate).ok_or(AggregateError::InvalidChild)?;
    out.extend(super::zk_merkle_hints(&shape, stack.lanes(), &summary.read.openings));
    Ok((out, summary.bytecode_point))
}
