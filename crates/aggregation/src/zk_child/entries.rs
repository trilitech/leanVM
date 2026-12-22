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
use primitives::field::F192;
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
    pub fn announced(program: &Program, public_input: &[F192; 2], proof: &[u8]) -> Result<Self, AggregateError> {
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

/// `log_2` of every TzEL program's instructions: TzEL pads each to `2^TZEL_KBC` (`compile_padded`), the shield's own
/// size, so that one mixed tree's leaf (`tree::mixed`), specialised to one bytecode size, verifies all of them.
pub const TZEL_KBC: usize = 15;

/// TzEL's 11 programs at rate 1/16, as their F192 zk proofs announce them (TzEL's `circuit/examples/zk_agg_cost.rs`,
/// `KIND=shapes`, two witnesses a program): one shape a program, whatever the witness. TzEL's
/// `circuit/tests/zk_children.rs` checks them against real proofs, and `tests::tzels_shapes_pass_the_zk_leafs_tests`
/// (ignored, on TzEL's proofs) runs the zk leaf's acceptance, rows, entry and tamper tests on each.
///
/// Every program is padded to `2^TZEL_KBC` instructions (TzEL's `PROGRAM_LOG_SIZE`): the padding leaves the table
/// rows as they were, and of the counts it changes only the 2-input programs' (their zk stack grew: 1905, 500, 537
/// where they were 1867, 494, 531 at `2^14`). The table rows are F128's; the record's counts grew by 7 hidden scalars
/// and 14 auxiliary values and rows each at F192.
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
        tx(15, 13, [687, 894, 2342, 880, 299, 241], [1850, 507, 544]),
        // transfers of 1 to 5 inputs
        tx(15, 13, [841, 1416, 1909, 1067, 331, 302], [1847, 507, 544]),
        tx(15, 14, [1533, 2370, 2572, 1696, 653, 586], [1914, 513, 550]),
        tx(15, 15, [2229, 3326, 3236, 2325, 975, 869], [1914, 513, 550]),
        tx(15, 15, [2930, 4286, 3901, 2954, 1297, 1152], [1943, 513, 550]),
        tx(15, 15, [3636, 5244, 4567, 3583, 1619, 1435], [1943, 513, 550]),
        // unshields of 1 to 5 inputs
        tx(15, 13, [842, 1467, 1899, 1061, 329, 298], [1847, 507, 544]),
        tx(15, 14, [1535, 2421, 2562, 1690, 651, 582], [1914, 513, 550]),
        tx(15, 15, [2231, 3380, 3226, 2319, 973, 865], [1914, 513, 550]),
        tx(15, 15, [2932, 4336, 3891, 2948, 1295, 1148], [1943, 513, 550]),
        tx(15, 15, [3637, 5295, 4557, 3577, 1617, 1431], [1943, 513, 550]),
    ]
};

/// The proof stream's capacity in a zk child (`ZK_STREAM_CAP`), its linear parts' run right past it. TzEL's zk
/// proofs read at most 2610 front scalars at rate 1/16 (F192); [`zk_child_hints`] refuses a proof that reads more.
pub(crate) const ZK_STREAM_CAP: usize = 4096;

/// The key table's two eq tables have `2^PHI_BITS` entries each (`ZK_PHI_BITS`): a key word's index in the key block
/// is below `2^(2 PHI_BITS)`.
const PHI_BITS: usize = 7;
// `zk_key_table` spells an entry's three words, `y^j` its limb `j`'s weight.
const _: () = assert!(verifier::zk::WORDS_PER_ENTRY == 3);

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

    /// The front scalars a proof of this shape reads, the opening's included: a dry walk of the native zk-mode
    /// verifier over the announcement, then zeros. Its bytecode is the all-zero one of `2^kbc` instructions, as in
    /// [`Self::zk_stack`]: the count depends on the shape alone.
    pub fn front_scalars(&self) -> usize {
        let prefix: Vec<u8> = (self.key().into_iter())
            .flat_map(|word| [word, 0, 0])
            .flat_map(u64::to_le_bytes)
            .collect();
        verifier::zk::outer::dry_front_scalars(&shape_bytecode(self.kbc), &prefix)
            .expect("a dry walk of an admitted shape")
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
            verifier::zk::WORDS_PER_ENTRY * self.shape().entries(),
            self.log_inv_rate,
        )?;
        // The committed columns, as the guest numbers them (`col_kappa_sources`: the KECCAK words and the columns
        // riding `q_keccak`'s slots are not).
        let committed = verifier::layout::column_kappa_sources(self.kbc);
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

/// Add the admitted entries (`ZKE_*`) and the whole child's constants to `map`, upstream's and the zk opening's placeholders. With no
/// entry for `kbc`, one whose key no proof announces (rate 0), so that every child is refused.
pub(crate) fn add_zk_child_placeholders(map: &mut BTreeMap<String, String>, kbc: usize, shapes: &ZkShapes) {
    let int = |name: &str| -> usize {
        map.get(&format!("{name}_PLACEHOLDER"))
            .and_then(|v| v.parse().ok())
            .expect(name)
    };
    let n_cols = int("N_COMMITTED_COLS");
    // The batch: the ring switch's claim, the pool's (the Keccak words' left out), the OOD claim, the row, mask and
    // group claims; the public input's three lines (the words' low limbs', high limbs', and the top limbs', zero) are
    // the pool's last.
    let n_claims = int("N_CLAIMS");
    assert_eq!(n_claims, int("N_BUS_CLAIMS") + int("N_COL_EVALS") + 3);
    let buffers = ints(map, "CLAIM_POINT_BUF");
    // The Keccak words' claims, which the batch leaves out (upstream's `POINT_BUF_KECCAK_OUT`).
    let keccak_out = 4;
    assert!(crate::guest::GUEST_SOURCE.contains("\nPOINT_BUF_KECCAK_OUT = 4\n"));
    let batched = 1 + buffers.iter().filter(|&&b| b != keccak_out).count() + 1 + verifier::zk::outer::ZK_EXTRA_CLAIMS;
    assert!(batched <= verifier::MAX_STACKED_CLAIMS, "{batched} claims batched");
    let (sizes, rates) = (shapes.sizes(), shapes.rates());
    let min_size = *sizes.start();
    // The key table reads the point's bits up to the key block's index bits.
    assert!(
        min_size >= 2 * PHI_BITS,
        "a zk stack holds a key block of 2 PHI_BITS index bits"
    );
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
            // `zk_key_table` computes whole groups of 2^PHI_BITS entries, each 3 of B's 2^PHI_BITS blocks.
            assert!(
                verifier::zk::WORDS_PER_ENTRY * shape.entries().div_ceil(1 << PHI_BITS) <= 1 << PHI_BITS,
                "a key word's index in two eq tables of PHI_BITS bits"
            );
            assert!(
                ZkShape::new(stack.stack_log, child.log_inv_rate).is_some(),
                "an admitted shape has a zk opening"
            );
            assert_eq!(shape.keys_at(), ZK_KEYS_AT);
            // `zk_key_table` reads a key word's index bits past `keys_offset` alone: the block is aligned to its size.
            assert_eq!(
                stack.keys_offset % (verifier::zk::WORDS_PER_ENTRY * shape.entries()).next_power_of_two(),
                0,
                "a key block aligned to its size"
            );
            // `zk_aux_section` absorbs 4 q + k auxiliary values, 1 <= k <= 4.
            assert!(shape.aux >= 1, "an admitted shape has an auxiliary value");
            // The proof's front scalars, the opening's included, fit the guest's stream.
            let scalars = child.front_scalars();
            assert!(
                scalars <= ZK_STREAM_CAP,
                "a zk child reads {scalars} front scalars, past ZK_STREAM_CAP"
            );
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
    // The key table's groups of 2^PHI_BITS entries (`zk_key_table`).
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
    let mut stream: Vec<F192> = scalars.iter().copied().map(from_scalar).collect();
    stream.resize(ZK_STREAM_CAP, F192::ZERO);
    let mut phi = vec![F192::ZERO; ZK_STREAM_CAP];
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
    // At least one auxiliary value (asserted of every entry at bake time): `zk_aux_section` absorbs 4 q + k, 1 <= k <= 4.
    let n = child.counts[1];
    let q = n.checked_sub(1).ok_or(AggregateError::InvalidChild)? / 4;
    out.push(("zk_aux_groups", vec![count(q), count(n - 4 * q - 1)]));
    let rows = child.counts[2];
    let block = 1 << super::tables::FOLD_LO;
    let blocks = rows.div_ceil(block);
    out.push(("zk_fold_blocks", vec![count(blocks), count(block * blocks - rows)]));
    // The linear parts' check: the hidden words, one run (the hidden section sends no clear word: it has no grind),
    // then the auxiliary run.
    let first = layout.hidden[0];
    if layout.hidden.iter().enumerate().any(|(i, &at)| at != first + i) {
        return Err(AggregateError::InvalidChild);
    }
    for len in [layout.hidden.len(), hints.aux.len()] {
        out.push(("zk_phi_chunks", vec![count(len / PHI_CHUNK), count(len % PHI_CHUNK)]));
    }
    let shape = ZkShape::new(stack.stack_log, child.log_inv_rate).ok_or(AggregateError::InvalidChild)?;
    out.extend(super::zk_merkle_hints(&shape, &summary.read.openings));
    Ok((out, summary.bytecode_point))
}
