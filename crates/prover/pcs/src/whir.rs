// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! WHIR with `K = GF(2)[x]/(x^64+x^4+x^3+x+1)` and
//! `E = K[y]/(y^3+y+1)`.
//!
//! The committed message is a
//! vector of [`F64`] values; every verifier challenge, fold-round message, weight,
//! and post-fold witness is [`F192`]-valued. A level's fold rounds are sumcheck rounds that fold its lanes
//! multilinearly.
//!
//! Representations:
//! - committed message / L0 codeword / L0 opened rows: `F64` (8 bytes)
//! - challenges, sumcheck messages, folded witnesses, deeper-level codewords
//!   and opened rows, `b_initial`, fold challenges: `F192` (24 bytes)
//! - the RS-encoding evaluation domain and all LCH twiddles stay in K, so the
//!   deeper-level (E-valued) encodes use K-twiddles via the mixed product
//!   [`F192::mul_base`] (3 PMULL) instead of a full E multiplication.
//!
//! Soundness note: the parameter search (`crates/verifier/tests/whir_table`) analyzes the challenge field
//! `E`; the committed alphabet remains `K = GF(2^64)`.

use crate::merkle;
use crate::ntt::{AdditiveNttF64, Codeword, Keep};
use crate::stack_open::Terms;
use fiat_shamir_prover::merkle::Hash;
use fiat_shamir_prover::{GrindFailed, ProverState};
use primitives::field::{Acc8, F64, F192, F192Unreduced, F192x8, fold_pairs8_ext, msg_terms8_ext, powers};
use primitives::multilinear::{eq_table, interp};
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicBool, Ordering};

use verifier::{INITIAL_FOLDING_FACTOR, QUERY_GRINDING_BITS, WhirConfig};

pub use crate::whir_induce::*;
use crate::whir_lanes;
use crate::whir_ntt_ext::*;

// ===================================================================
// Multilinear helpers over E
// ===================================================================

/// Mixed inner product `Σ_i b[i] · witness[i]` (E x K via `mul_base`). The
/// evaluation-claim `target` for a K-witness against an E-basis.
pub fn inner_product_base_ext(witness: &[F64], b: &[F192]) -> F192 {
    assert_eq!(witness.len(), b.len());
    if witness.len() < PAR_THRESHOLD {
        return witness.iter().zip(b.iter()).map(|(&w, &e)| e.mul_base(w)).sum();
    }
    parallel::map_reduce(
        witness.len(),
        || F192::ZERO,
        |i| b[i].mul_base(witness[i]),
        |a, v| a + v,
    )
}

// ===================================================================
// Commit: F64 message -> interleaved RS codeword -> Merkle root
// ===================================================================

/// Public commitment for an `F64` message: the L0 Merkle root.
#[derive(Clone, Debug)]
pub struct Commitment {
    pub root: Hash,
}

/// Prover-side state retained after commit for the opening phase. The message
/// itself is not stored; the caller retains it for opening, and an opening of a
/// codeword the encode did not keep recomputes the rows a query reads from it.
pub struct ProverData {
    ntt: AdditiveNttF64,
    codeword: Codeword,
    /// Words per codeword row: the committed lanes, with zero lanes in front up to the vector width.
    row_words: usize,
    pub(crate) merkle_tree: merkle::CutTree,
    /// A zk-mode level 0's paddings and salts (`doc/zk-mode.md`, "Commit"); `None` in a plain commitment.
    zk: Option<ZkLevel0>,
}

/// What a zk-mode level 0 keeps past its padded codeword: the paddings, `npad` words per lane, lane 0 first, and each
/// leaf's salt, [`verifier::zk::SALT_WORDS`] words, leaf 0 first.
struct ZkLevel0 {
    pads: Vec<F64>,
    salts: Vec<F64>,
}

/// The largest L0 codeword the commit keeps where [`primitives::REBUILD_OVER_STORE`], in bytes, a quarter of it when
/// [`set_low_memory`] is on.
///
/// - Up to it, the commit keeps the codeword before its deep layers: its size adds to the peak memory, and it saves
///   the opening a rebuild from the stack and the encode a second stage fill.
/// - Above it, the codeword dominates the peak: when one gathered pass covers the layers before the deep pass,
///   the commit keeps none and encodes half of the cosets at a time; otherwise it keeps them as below.
const KEEP_CODEWORD_MAX_BYTES: usize = 1 << 32;

static LOW_MEMORY: AtomicBool = AtomicBool::new(false);

/// Sets whether commits keep an L0 codeword only up to 1 GiB, not 4 GiB: lower peak memory, slower proving.
pub fn set_low_memory(on: bool) {
    LOW_MEMORY.store(on, Ordering::Relaxed);
}

/// Commit to the `F64` message of a `2^log_n`-word witness: the message is its
/// leading `n_lanes` lane blocks of `2^(log_n - INITIAL_FOLDING_FACTOR)` words each, one
/// RS codeword per lane, Merkle-committed one leaf per codeword position, the
/// leaf being that position across all `2^INITIAL_FOLDING_FACTOR` lanes.
///
/// `n_lanes` is read off the message length, and `n_lanes < 2^INITIAL_FOLDING_FACTOR` is
/// the padding-free case: the stacked witness's zero tail is whole lanes, so those
/// lanes are never encoded. Their codeword is zero (the encoding is linear), so the
/// leaf image is the one a full-width commitment would have hashed, with those
/// zeros LEADING it: lane `t` of the codeword is message block `n_lanes-1-t`, which
/// puts them at the front of the image where their whole chunks are one sponge
/// state every leaf shares. Only the image's tail, the committed lanes, rides
/// the proof.
///
/// The encoded row is padded to a whole AVX-512 vector of lanes with zero lanes
/// in front, so the NTT has no masked tail. The padding is the image's zeros and
/// never rides the proof.
pub fn commit(message: &[F64], log_n: usize, log_inv_rate: usize) -> (Commitment, ProverData) {
    let max_keep = if LOW_MEMORY.load(Ordering::Relaxed) {
        KEEP_CODEWORD_MAX_BYTES / 4
    } else {
        KEEP_CODEWORD_MAX_BYTES
    };
    commit_keeping(message, log_n, log_inv_rate, max_keep)
}

/// [`commit`], with `max_keep` in place of [`KEEP_CODEWORD_MAX_BYTES`].
fn commit_keeping(message: &[F64], log_n: usize, log_inv_rate: usize, max_keep: usize) -> (Commitment, ProverData) {
    assert!(log_inv_rate >= 1, "log_inv_rate must be >= 1 for a non-trivial RS code");
    assert!(
        log_n > INITIAL_FOLDING_FACTOR,
        "witness must be wider than the interleaving"
    );
    let log_rows = log_n - INITIAL_FOLDING_FACTOR;
    let n_lanes = message.len() >> log_rows;
    assert_eq!(message.len(), n_lanes << log_rows, "message is whole lane blocks");
    assert!(
        (1..=1usize << INITIAL_FOLDING_FACTOR).contains(&n_lanes),
        "at most 2^INITIAL_FOLDING_FACTOR lanes carry data"
    );
    let k_code = log_rows + log_inv_rate;
    let n_positions = 1usize << k_code;
    let row_words = n_lanes.next_multiple_of(8).min(1usize << INITIAL_FOLDING_FACTOR);

    // Leaves are hashed as the encode finishes each block of rows.
    let tree = merkle::MerkleBuilder::new(n_positions, row_words, n_lanes, 1usize << INITIAL_FOLDING_FACTOR);
    let ntt = AdditiveNttF64::standard(k_code);
    let codeword =
        tracing::info_span!("NTT", kind = "base encode", log_domain = k_code, lanes = row_words).in_scope(|| {
            let on_rows = |row, rows: &[F64]| tree.absorb(row, rows);
            let keep = if !primitives::REBUILD_OVER_STORE {
                Keep::Whole
            } else if n_positions * row_words * size_of::<F64>() > max_keep {
                Keep::Nothing
            } else {
                Keep::BeforeDeep
            };
            ntt.encode_lane_major(message, n_lanes, row_words, log_inv_rate, keep, &on_rows)
        });
    let merkle_tree = tracing::info_span!("Merkle").in_scope(|| tree.finish());
    let root = merkle_tree.root();

    (
        Commitment { root },
        ProverData {
            ntt,
            codeword,
            row_words,
            merkle_tree,
            zk: None,
        },
    )
}

/// [`commit`] with every lane padded (`doc/zk-mode.md`, "Commit"): lane `u`'s codeword at `x` is its plain one plus
/// `M(x) R_u(x)`, `M(x) = What_kappa(x + s)` the padding multiplier ([`verifier::zk_padding_factor`]), `R_u` the
/// novel-basis polynomial of the `npad` words `pads[u npad..]`, `kappa` the lane's variables and `s` the first basis
/// element past the domain. Row `x`'s leaf is salted: it is `salts[SALT_WORDS x..]` then the lanes. Every lane is
/// committed, and the codeword is kept whole.
pub(crate) fn commit_padded(
    message: &[F64],
    log_n: usize,
    log_inv_rate: usize,
    pads: Vec<F64>,
    salts: Vec<F64>,
) -> (Commitment, ProverData) {
    const SALT: usize = verifier::zk::SALT_WORDS;
    let n_lanes = 1usize << INITIAL_FOLDING_FACTOR;
    let log_rows = log_n - INITIAL_FOLDING_FACTOR;
    assert_eq!(message.len(), n_lanes << log_rows, "a zk stack commits every lane");
    let npad = pads.len() / n_lanes;
    assert!(pads.len() == n_lanes * npad && 0 < npad && npad <= 1 << log_rows);
    let log_domain = log_rows + log_inv_rate;
    assert_eq!(salts.len(), SALT << log_domain, "a salt per leaf");
    let ntt = AdditiveNttF64::standard(log_domain);
    let no_rows = |_, _: &[F64]| {};
    let encode = |message: &[F64], log_inv_rate| match ntt.encode_lane_major(
        message,
        n_lanes,
        n_lanes,
        log_inv_rate,
        Keep::Whole,
        &no_rows,
    ) {
        Codeword::Whole(words, plan) => (words, plan),
        _ => unreachable!("a whole codeword is kept"),
    };
    let (mut words, plan) = tracing::info_span!("NTT", kind = "base encode", log_domain, lanes = n_lanes)
        .in_scope(|| encode(message, log_inv_rate));
    // The paddings' codewords: a message of `2^p >= npad` words per lane, at the rate that fills the domain.
    let log_pad = npad.next_power_of_two().ilog2() as usize;
    let mut pad_message = vec![F64::ZERO; n_lanes << log_pad];
    for (lane, pad) in pad_message.chunks_exact_mut(1 << log_pad).zip(pads.chunks_exact(npad)) {
        lane[..npad].copy_from_slice(pad);
    }
    let (padding, _) = tracing::info_span!("NTT", kind = "padding encode", log_domain, lanes = n_lanes)
        .in_scope(|| encode(&pad_message, log_domain - log_pad));
    // The multiplier `M(x) = What_kappa(x + s)`: `What_kappa` is F_2-linear, its value at a point the sum of its
    // values at the point's bits.
    let subspace = verifier::Subspace::new(log_rows);
    let bits: Vec<verifier::K> = (0..log_domain)
        .map(|j| subspace.at(verifier::K(1 << j))[log_rows])
        .collect();
    let shift = subspace.at(verifier::K(1 << log_domain));
    const ROWS: usize = 1 << 10;
    parallel::chunks_mut(&mut words, ROWS * n_lanes, |i, rows| {
        for (r, row) in rows.chunks_exact_mut(n_lanes).enumerate() {
            let q = i * ROWS + r;
            let what_x = (bits.iter().enumerate())
                .filter(|(j, _)| (q >> j) & 1 == 1)
                .fold(verifier::K(0), |acc, (_, &b)| acc + b);
            // `What_kappa(x + s) = What_kappa(x) + What_kappa(s)` ([`verifier::zk_padding_factor`]).
            let factor = F64((what_x + shift[log_rows]).0);
            for (word, &pad) in row.iter_mut().zip(&padding[q * n_lanes..][..n_lanes]) {
                *word += factor * pad;
            }
        }
    });
    drop(padding);
    // Each row behind its salt, hashed a block at a time.
    let row_words = SALT + n_lanes;
    let n_positions = 1usize << log_domain;
    let tree = merkle::MerkleBuilder::new(n_positions, row_words, row_words, row_words);
    let block = n_positions.min(ROWS);
    tracing::info_span!("Leaves").in_scope(|| {
        parallel::for_each(n_positions / block, |b| {
            let mut salted = vec![F64::ZERO; block * row_words];
            for (r, row) in salted.chunks_exact_mut(row_words).enumerate() {
                let q = b * block + r;
                row[..SALT].copy_from_slice(&salts[q * SALT..][..SALT]);
                row[SALT..].copy_from_slice(&words[q * n_lanes..][..n_lanes]);
            }
            tree.absorb(b * block, &salted);
        })
    });
    let merkle_tree = tracing::info_span!("Merkle").in_scope(|| tree.finish());
    let root = merkle_tree.root();
    (
        Commitment { root },
        ProverData {
            ntt,
            codeword: Codeword::Whole(words, plan),
            row_words: n_lanes,
            merkle_tree,
            zk: Some(ZkLevel0 { pads, salts }),
        },
    )
}

/// Codeword + Merkle tree for one deeper WHIR commitment level: a row is one position across the
/// `num_interleaved` lanes, one Merkle leaf of `num_interleaved * 24` bytes.
///
/// A codeword kept before its deep layers has them finished on the rows a query opens.
pub(crate) struct LigeroWitness {
    ntt: AdditiveNttF64,
    codeword: Codeword,
    pub tree: merkle::CutTree,
    pub block_len: usize,
    pub num_interleaved: usize,
}

impl LigeroWitness {
    /// The rows at the sorted `positions`, back to back, each as the K words its Merkle leaf is hashed from.
    fn opened_words(&self, positions: &[usize]) -> Vec<F64> {
        self.ntt.rows(&self.codeword, &[], positions)
    }

    /// The rows at `queries`, in order and back to back, and their opening.
    fn open(&self, queries: &[usize]) -> (Vec<F192>, Vec<u8>) {
        let group = self.tree.group_positions(queries);
        let group_rows = self.opened_words(&group);
        let row_words = 3 * self.num_interleaved;
        let row = |q| fetched_row(&group, &group_rows, row_words, q);
        let mut rows = Vec::with_capacity(queries.len() * self.num_interleaved);
        rows.extend(queries.iter().flat_map(|&q| {
            row(q)
                .as_chunks::<3>()
                .0
                .iter()
                .map(|w| F192::new(w[0].0, w[1].0, w[2].0))
        }));
        let opening = self.tree.open(queries, row_words, row_words, &group_rows, row);
        (rows, opening)
    }

    #[inline]
    pub fn root(&self) -> Hash {
        self.tree.root()
    }
}

/// Commit an extension-field polynomial at one recursive WHIR level.
///
/// - Each lane of the row-major message is RS-encoded with base-field twiddles.
/// - The codeword is then Merkle-committed, one leaf per row.
pub(crate) fn ligero_commit_ext(
    poly: &[F192],
    log_msg_cols: usize,
    log_num_interleaved: usize,
    log_inv_rate: usize,
) -> LigeroWitness {
    let ntt = AdditiveNttF64::standard(log_msg_cols + log_inv_rate);
    let msg_cols = 1usize << log_msg_cols;
    let num_interleaved = 1usize << log_num_interleaved;
    let block_len = msg_cols << log_inv_rate;
    let log_block_len = log_msg_cols + log_inv_rate;
    assert_eq!(poly.len(), num_interleaved * msg_cols);

    // One leaf per row, its F192s as K words: hashed as the encode finishes each block.
    let row_words = 3 * num_interleaved;
    let builder = merkle::MerkleBuilder::new(block_len, row_words, row_words, row_words);
    let codeword = tracing::info_span!(
        "NTT",
        kind = "extension encode",
        log_domain = log_block_len,
        lanes = num_interleaved
    )
    .in_scope(|| {
        let on_rows = |row, rows: &[F64]| builder.absorb(row, rows);
        let defer_deep = primitives::REBUILD_OVER_STORE;
        ntt.encode_interleaved_with(words(poly), row_words, log_inv_rate, defer_deep, &on_rows)
    });
    let tree = tracing::info_span!("Merkle").in_scope(|| builder.finish());

    LigeroWitness {
        ntt,
        codeword,
        tree,
        block_len,
        num_interleaved,
    }
}

// ===================================================================
// The final level's sumcheck over E
// ===================================================================
//
// Each round sends (u_0, u_2) of the quadratic
// q(X) = u_0 + u_1 X + u_2 X^2 with q(0) + q(1) = T_r, verifier derives
// u_1 = T_r + u_2 (char 2), round eval q(r) = u_0 + r T_r + (r + r^2) u_2.

/// (u_0, u_2) per round in E.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SumcheckMessage {
    pub(crate) u_0: F192,
    pub(crate) u_2: F192,
}

/// Transmit the constant and quadratic coefficients (the claim fixes the linear one).
fn send_msg(ps: &mut ProverState, m: SumcheckMessage) {
    ps.add_round_poly(&[m.u_0, F192::ZERO, m.u_2], false);
}

/// Round-quadratic in coefficient form `c + b X + a X^2`.
#[derive(Clone, Copy, Debug)]
struct RoundQuad {
    c: F192, // u_0
    b: F192, // u_1 (X coeff), derived from T_r and u_2
    a: F192, // u_2 (X^2 coeff)
}

impl RoundQuad {
    /// The quadratic a round message stands for, given the claim it answers:
    /// `h(0) + h(1) = claim` fixes the linear coefficient.
    #[inline]
    fn from_msg(msg: SumcheckMessage, t_r: F192) -> Self {
        Self {
            c: msg.u_0,
            b: t_r + msg.u_2,
            a: msg.u_2,
        }
    }
    #[inline]
    fn eval(&self, r: F192) -> F192 {
        (self.a * r + self.b) * r + self.c
    }
}

/// `out[j] = interp(x[2j], x[2j + 1], r)`. Returns `out`, written.
#[inline(always)]
fn fold_adjacent<'o>(out: &'o mut [MaybeUninit<F192>], x: &[F192], r: F192) -> &'o mut [F192] {
    assert_eq!(x.len(), 2 * out.len(), "a pair per output");
    let (o8, o_r) = out.as_chunks_mut::<8>();
    let (x16, x_r) = x.as_chunks::<16>();
    for (d, c) in o8.iter_mut().zip(x16) {
        let (even, odd) = deinterleave(c);
        *d = fold_pairs8_ext(&even, &odd, r).map(MaybeUninit::new);
    }
    for (d, p) in o_r.iter_mut().zip(x_r.as_chunks::<2>().0.iter()) {
        d.write(interp(p[0], p[1], r));
    }
    // SAFETY: `x` holds a pair per output, so the eights and the rest cover `out`, each element written once.
    unsafe { out.assume_init_mut() }
}

/// The even and the odd elements of sixteen consecutive ones.
#[inline]
fn deinterleave(x: &[F192; 16]) -> ([F192; 8], [F192; 8]) {
    let [lo, hi] = x.as_chunks::<8>().0 else { unreachable!() };
    let (even, odd) = F192x8::even_odd(F192x8::from_array(lo), F192x8::from_array(hi));
    (even.to_array(), odd.to_array())
}

/// `(sum f0*b0, sum (f0+f1)*(b0+b1))` over the adjacent pairs `(f[2j], f[2j + 1])`, unreduced. A trailing odd
/// element contributes nothing.
#[inline]
pub(crate) fn adjacent_dots(f: &[F192], b: &[F192]) -> (Acc8, Acc8) {
    let (f16, f_r) = f.as_chunks::<16>();
    let (b16, b_r) = b.as_chunks::<16>();
    let (mut u_0, mut u_2) = (Acc8::ZERO, Acc8::ZERO);
    for (x, y) in f16.iter().zip(b16) {
        let ((f0, f1), (b0, b1)) = (deinterleave(x), deinterleave(y));
        let (t_0, t_2) = msg_terms8_ext(&f0, &f1, &b0, &b1);
        u_0 ^= t_0;
        u_2 ^= t_2;
    }
    // Fewer than eight pairs are left: scalar products, summed before they enter an accumulator.
    let (mut r_0, mut r_2) = (F192Unreduced::ZERO, F192Unreduced::ZERO);
    for (p, q) in f_r.as_chunks::<2>().0.iter().zip(b_r.as_chunks::<2>().0.iter()) {
        r_0 ^= p[0].mul_unreduced(q[0]);
        r_2 ^= (p[0] + p[1]).mul_unreduced(q[0] + q[1]);
    }
    u_0 ^= Acc8::from(r_0);
    u_2 ^= Acc8::from(r_2);
    (u_0, u_2)
}

/// The round message of `f` against `b`.
fn round_msg_lsb(f: &[F192], b: &[F192]) -> SumcheckMessage {
    let n = f.len();
    debug_assert!(n.is_power_of_two() && n >= 2);
    debug_assert_eq!(b.len(), n);

    // `ROUND_CHUNK` is even, so no pair straddles two tasks.
    let dots = |c: usize| {
        let at = c * ROUND_CHUNK..(c * ROUND_CHUNK + ROUND_CHUNK).min(n);
        adjacent_dots(&f[at.clone()], &b[at])
    };
    let add = |(mut a0, mut a2): (Acc8, Acc8), (c0, c2): (Acc8, Acc8)| {
        a0 ^= c0;
        a2 ^= c2;
        (a0, a2)
    };
    let (n_tasks, zero) = (n.div_ceil(ROUND_CHUNK), (Acc8::ZERO, Acc8::ZERO));
    let (u_0, u_2) = if n / 2 < PAR_THRESHOLD {
        (0..n_tasks).map(dots).fold(zero, add)
    } else {
        parallel::map_reduce(n_tasks, || zero, dots, add)
    };
    SumcheckMessage {
        u_0: u_0.reduce(),
        u_2: u_2.reduce(),
    }
}

/// Outputs a fused fold writes before its message reads them, so the reads hit settled stores rather than stores
/// still in flight.
const FOLD_STAGE: usize = 256;

/// Fold outputs of at least this many elements (8 MiB) take streaming stores.
///
/// An output this large is evicted from a worker's share of the L3 before the next round reads it, so an ordinary
/// store only adds the line fetch.
const STREAM_FOLD_MIN: usize = 1 << 19;

/// Fused fold + next-round message: the witness and the basis fold, and the
/// next-round message is built over the freshly folded values in the same pass.
fn fold_and_msg_lsb(f: &[F192], b: &[F192], r: F192) -> (Vec<F192>, Vec<F192>, SumcheckMessage) {
    let n = f.len();
    debug_assert!(n.is_power_of_two() && n >= 2);
    debug_assert_eq!(b.len(), n);
    let half = n / 2;

    // `half` is a power of two and so are `ROUND_CHUNK` and `FOLD_STAGE`: every window has even
    // length and starts at an even index, so no message pair straddles one.
    let stream = half >= STREAM_FOLD_MIN;
    let task = |ci: usize, fc: &mut [MaybeUninit<F192>], bc: &mut [MaybeUninit<F192>]| {
        let base = ci * ROUND_CHUNK;
        let len = fc.len();
        let mut acc = (Acc8::ZERO, Acc8::ZERO);
        let fold = |fo: &mut [MaybeUninit<F192>], bo: &mut [MaybeUninit<F192>], at: std::ops::Range<usize>| {
            let fo = fold_adjacent(fo, &f[at.clone()], r);
            let bo = fold_adjacent(bo, &b[at], r);
            adjacent_dots(fo, bo)
        };
        let (mut sf, mut sb) = ([MaybeUninit::uninit(); FOLD_STAGE], [MaybeUninit::uninit(); FOLD_STAGE]);
        // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
        let st = unsafe { primitives::stream::Stream::new() };
        for s in (0..len).step_by(FOLD_STAGE) {
            let k = FOLD_STAGE.min(len - s);
            let at = 2 * (base + s)..2 * (base + s + k);
            let (u_0, u_2) = if stream {
                // Folded in L1, then streamed: an output this large is not read back from cache.
                let d = fold(&mut sf[..k], &mut sb[..k], at);
                // SAFETY: `fold` wrote the first `k` elements of both stages.
                let (sf, sb) = unsafe { (sf[..k].assume_init_ref(), sb[..k].assume_init_ref()) };
                st.copy(&mut fc[s..s + k], sf);
                st.copy(&mut bc[s..s + k], sb);
                d
            } else {
                fold(&mut fc[s..s + k], &mut bc[s..s + k], at)
            };
            acc.0 ^= u_0;
            acc.1 ^= u_2;
        }
        acc
    };
    // One output per input pair, so the tasks write every slot of `nf` and `nb`.
    let mut msg = (Acc8::ZERO, Acc8::ZERO);
    // SAFETY: the fill writes every element before it reads any.
    let [nf, nb] = unsafe {
        primitives::filled_vecs([half; 2], |[nf, nb]| {
            msg = accumulate_msg_chunks(nf, nb, ROUND_CHUNK, task)
        })
    };
    let (u_0, u_2) = msg;
    (
        nf,
        nb,
        SumcheckMessage {
            u_0: u_0.reduce(),
            u_2: u_2.reduce(),
        },
    )
}

/// Below this many items a pass runs on the calling thread: a dispatch costs more than it saves.
const PAR_THRESHOLD: usize = 4096;

/// Elements per task wherever a round is chunked.
const ROUND_CHUNK: usize = 2048;

/// Sum the per-task `(u_0, u_2)` accumulators of `task(i, ..)`, which fills chunk `i` of two output tables,
/// sequentially for the small instances where dispatch costs more than the work. Unreduced accumulators
/// combine by XOR and `reduce` is linear, so both paths land on the same message.
#[inline]
fn accumulate_msg_chunks(
    f: &mut [MaybeUninit<F192>],
    b: &mut [MaybeUninit<F192>],
    chunk: usize,
    task: impl Fn(usize, &mut [MaybeUninit<F192>], &mut [MaybeUninit<F192>]) -> (Acc8, Acc8) + Sync,
) -> (Acc8, Acc8) {
    if f.len() < PAR_THRESHOLD {
        let (mut u_0, mut u_2) = (Acc8::ZERO, Acc8::ZERO);
        for (t, (fc, bc)) in f.chunks_mut(chunk).zip(b.chunks_mut(chunk)).enumerate() {
            let (t0, t2) = task(t, fc, bc);
            u_0 ^= t0;
            u_2 ^= t2;
        }
        (u_0, u_2)
    } else {
        parallel::map_reduce_chunks_mut(
            [f, b],
            [chunk; 2],
            || (),
            || (Acc8::ZERO, Acc8::ZERO),
            |(), acc, t, [fc, bc]| {
                let (t0, t2) = task(t, fc, bc);
                acc.0 ^= t0;
                acc.1 ^= t2;
            },
            |(mut a0, mut a2), (c0, c2)| {
                a0 ^= c0;
                a2 ^= c2;
                (a0, a2)
            },
        )
    }
}

/// `x`'s adjacent pairs folded at `r`.
fn fold_lsb(x: &[F192], r: F192) -> Vec<F192> {
    // SAFETY: the fill writes every element before it reads any.
    unsafe {
        primitives::filled_vec(x.len() / 2, |out| {
            parallel::chunks_mut(out, ROUND_CHUNK, |i, out| {
                let at = 2 * i * ROUND_CHUNK..2 * (i * ROUND_CHUNK + out.len());
                fold_adjacent(out, &x[at], r);
            })
        })
    }
}

/// `acc[j] += s * v[j]`, eight at a time where the multiplier is wide.
#[inline]
fn add_scaled(acc: &mut [F192], v: &[F192], s: F192) {
    let (a8, a_r) = acc.as_chunks_mut::<8>();
    let (v8, v_r) = v.as_chunks::<8>();
    let s8 = F192x8::splat(s);
    for (a, v) in a8.iter_mut().zip(v8) {
        *a = (F192x8::from_array(a) + s8 * F192x8::from_array(v)).to_array();
    }
    for (a, &v) in a_r.iter_mut().zip(v_r) {
        *a += s * v;
    }
}

/// An opened row's lanes, in fold order, folded by the level's challenges: round `j` takes lanes `2m` and `2m + 1`
/// to `interp(v_2m, v_2m+1, r_j)`.
pub(crate) fn fold_row(row: impl IntoIterator<Item = F192>, rs: &[F192]) -> F192 {
    let mut vals: Vec<F192> = row.into_iter().collect();
    assert_eq!(vals.len(), 1 << rs.len(), "a row holds one value per lane");
    for &r in rs {
        let half = vals.len() / 2;
        for i in 0..half {
            vals[i] = interp(vals[2 * i], vals[2 * i + 1], r);
        }
        vals.truncate(half);
    }
    vals[0]
}

/// The paddings (`npad` words per committed lane, lane 0 first) folded as the lanes are by `challenges`, one round
/// per lane variable: `padfold = sum_u eq(challenges, u) R_u`, `npad` coefficients.
fn fold_pads(pads: &[F64], npad: usize, challenges: &[F192]) -> Vec<F192> {
    let lanes = 1 << challenges.len();
    assert_eq!(pads.len(), lanes * npad);
    // Coefficient `c` of lane `u` at `c * lanes + u`: a round's pairs are the lanes' low bits.
    let mut f = vec![F192::ZERO; npad * lanes];
    for (lane, pad) in pads.chunks_exact(npad).enumerate() {
        for (c, &word) in pad.iter().enumerate() {
            f[c * lanes + lane] = F192::from(word);
        }
    }
    for &alpha in challenges {
        f = f.as_chunks::<2>().0.iter().map(|&[a, b]| interp(a, b, alpha)).collect();
    }
    f
}

/// A padded level 0's share of a folded row at a point of its domain: `M(x) padfold(x)`, `M` the padding multiplier
/// ([`verifier::zk_padding_factor`]) and `padfold` read in the novel basis.
struct PaddingShare {
    subspace: verifier::Subspace,
    /// `What_i(s)`, `s` the first basis element past the domain.
    shift: Vec<verifier::K>,
}

impl PaddingShare {
    /// For a level 0 of `kappa` variables per lane over a domain of `2^log_domain` points.
    fn new(kappa: usize, log_domain: usize) -> Self {
        let subspace = verifier::Subspace::new(kappa);
        let shift = subspace.at(verifier::K(1 << log_domain));
        Self { subspace, shift }
    }

    fn at(&self, padfold: &[F192], q: usize) -> F192 {
        let what = self.subspace.at(verifier::K(q as u64));
        let factor = F64(verifier::zk_padding_factor(&what, &self.shift).0);
        let x_j = |j: usize| {
            (what.iter().enumerate())
                .filter(|(i, _)| (j >> i) & 1 == 1)
                .fold(F64::ONE, |acc, (_, w)| acc * F64(w.0))
        };
        let value: F192 = padfold.iter().enumerate().map(|(j, &c)| c.mul_base(x_j(j))).sum();
        value.mul_base(factor)
    }
}

/// The weight the opening starts from, as terms: the table `A`, one row of [`Terms::n_terms`] per lane, and the
/// terms themselves, which project lanes onto them and lift a row of `A` over a lane.
pub(crate) struct InitialBasis {
    pub(crate) a: Vec<F192>,
    pub(crate) terms: Terms,
}

/// `count` query positions in transcript order, duplicates kept, for `count >= 1`. `block_len = 2^d`; each squeezed
/// element yields `⌊192/d⌋` positions as its disjoint d-bit chunks, low bits first and possibly straddling two limbs,
/// as `verifier`'s `whir.rs` reads them. The opening carries a repeated position once.
fn sample_queries_ordered(ch: &mut ProverState, block_len: usize, count: usize) -> Vec<usize> {
    let d = block_len.trailing_zeros() as usize;
    let per = 192 / d;
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let [c0, c1, c2] = ch.sample().to_limbs();
        let limbs = [c0, c1, c2, 0];
        for j in 0..per.min(count - out.len()) {
            let (limb, shift) = (j * d / 64, j * d % 64);
            let window = (limbs[limb] as u128 | (limbs[limb + 1] as u128) << 64) >> shift;
            out.push(window as usize & (block_len - 1));
        }
    }
    out
}

/// The row at position `q` out of `rows`, `row_words` each, back to back, which hold the sorted `group` positions.
fn fetched_row<'a>(group: &[usize], rows: &'a [F64], row_words: usize, q: usize) -> &'a [F64] {
    let k = group.binary_search(&q).expect("a fetched row");
    &rows[k * row_words..][..row_words]
}

/// One level's claims batched into the running one with powers of the level's challenge `lambda`, the running claim
/// keeping `lambda^0 = 1`: claim `tau` (counting from 1) adds `lambda^tau` times its weight and its value.
fn glue<const N: usize>(w: &mut [F192], claim: &mut F192, pending: [(Vec<F192>, F192); N], lambda: F192) {
    let scalars = &powers(lambda, N + 1)[1..];
    for ((b_new, value), &scalar) in pending.iter().zip(scalars) {
        assert_eq!(b_new.len(), w.len());
        *claim += scalar * *value;
    }
    let chunk = parallel::recommended_chunk_size(w.len());
    parallel::chunks_mut(w, chunk, |i, acc| {
        let at = i * chunk..i * chunk + acc.len();
        for ((b_new, _), &scalar) in pending.iter().zip(scalars) {
            add_scaled(acc, &b_new[at.clone()], scalar);
        }
    });
}

/// The tail sumcheck on `<w, f> = claim` over the low variables first, each round's message sent before its
/// challenge. Returns the claim it ends on, with `f` and `w` folded to one value each.
fn tail_sumcheck(ps: &mut ProverState, mut f: Vec<F192>, mut w: Vec<F192>, mut claim: F192) -> (F192, F192, F192) {
    let rounds = f.len().ilog2();
    let mut msg = round_msg_lsb(&f, &w);
    for j in 0..rounds {
        let _span = tracing::info_span!("Tail round", round = j).entered();
        send_msg(ps, msg);
        let r = ps.sample();
        claim = RoundQuad::from_msg(msg, claim).eval(r);
        if f.len() > 2 {
            (f, w, msg) = fold_and_msg_lsb(&f, &w, r);
        } else {
            (f, w) = (vec![interp(f[0], f[1], r)], vec![interp(w[0], w[1], r)]);
        }
    }
    (claim, f[0], w[0])
}

/// Run one level's `k` fold rounds on `p` and `w` from `claim`: each sends its message, draws its challenge and folds
/// the low variable. Returns the challenges and the claim they end on.
fn fold_rounds(
    ps: &mut ProverState,
    p: &mut Vec<F192>,
    w: &mut Vec<F192>,
    mut claim: F192,
    k: usize,
    level: usize,
) -> (Vec<F192>, F192) {
    let mut rs = Vec::with_capacity(k);
    let mut msg = round_msg_lsb(p, w);
    for j in 0..k {
        let _span = tracing::info_span!("Fold round", level, round = j).entered();
        send_msg(ps, msg);
        let r = ps.sample();
        claim = RoundQuad::from_msg(msg, claim).eval(r);
        if j + 1 < k {
            let (nf, nb, next) = fold_and_msg_lsb(p, w, r);
            (*p, *w, msg) = (nf, nb, next);
        } else {
            // The level glues its claims before the next message, so the last fold sends none.
            (*p, *w) = (fold_lsb(p, r), fold_lsb(w, r));
        }
        rs.push(r);
    }
    (rs, claim)
}

/// A zk-mode opening's hiding check (`crate::zk_checks`) on level 0's challenges and its rounds' messages, each round's
/// `h(0)` and `X^2` coefficient.
pub(crate) type HidingCheck<'a> = dyn Fn(&[F192], &[[F192; 2]]) -> bool + 'a;

/// What level 0's fold rounds run on.
pub(crate) enum Level0<'a> {
    /// The stack's lane blocks that carry data, and the weight as terms: a plain opening.
    Lanes { witness: Vec<F64>, basis: InitialBasis },
    /// A zk stack's every lane and its weight written out, lanes interleaved word by word (word `x` of lane `l` at
    /// `64 x + l`), and the opening's hiding check, run on level 0's challenges (`doc/zk-mode.md`, "Open").
    Dense {
        p: Vec<F192>,
        w: Vec<F192>,
        check: &'a HidingCheck<'a>,
    },
}

/// Prove `Σ_x witness(x) · b_initial(x) = target` against the L0 commitment
/// produced by [`commit`] at `log_inv_rate = config.log_inv_rates[0]`.
///
/// `witness` is owned: where the L0 open recomputes the codeword rows it reads, it keeps it until then.
/// Otherwise the last level-0 round reads it last, and the large committed stack is gone before the level-1 commit
/// allocates.
///
/// `witness` may be shorter than `2^log_n`: it is a whole number of lane blocks, zero past them. The level-0 rounds
/// project only those, while `b_initial` keeps the weight over every lane.
///
/// Every level's fold rounds are degree-2 sumcheck rounds on the folded polynomial against the running weight, each
/// folding one lane variable. A non-final level then commits the whole folded polynomial as the next level's message,
/// binds it with one OOD point, then opens its own oracle at its queries, whose folded rows and column weights are
/// glued into the running claim. The final level sends its folded polynomial and closes with a sumcheck over it.
///
/// Scalars enter the shared transcript as they are transmitted. The caller has already bound the initial commitment
/// and target.
///
/// A zk-mode opening ([`Level0::Dense`], `prover_data` from [`commit_padded`]) runs level 0's rounds on the weight
/// written out, then its hiding check, which marks the transcript rejected if it fails ([`ProverState::reject`]), then
/// sends `padfold`, the paddings folded as the lanes are (`doc/zk-mode.md`, "Open"). Its level-0 rows are salted, and
/// each takes the padding's share off before it is folded. Every message is in the clear.
pub(crate) fn recursive_prover_with_prepared_basis(
    config: &WhirConfig,
    log_n: usize,
    level0: Level0<'_>,
    target: F192,
    prover_data: ProverData,
    ps: &mut ProverState,
) -> Result<(), GrindFailed> {
    let r = config.folds.len() - 1;
    let initial_k = config.folds[0];

    let log_msg_cols_0 = log_n - initial_k;
    let block_len_0 = 1usize << (log_msg_cols_0 + config.log_inv_rates[0]);
    let num_interleaved_0 = 1usize << initial_k;
    // The committed lanes: only the ones that carry data, so the witness is a
    // whole number of lane blocks but generally NOT `2^log_n` words.
    let lane_block = 1usize << log_msg_cols_0;
    let n_lanes = match &level0 {
        Level0::Lanes { witness, .. } => witness.len() / lane_block,
        Level0::Dense { p, .. } => p.len() / lane_block,
    };
    assert_eq!(
        n_lanes * lane_block,
        n_lanes << log_msg_cols_0,
        "witness is whole lane blocks"
    );
    assert!(
        n_lanes >= 1 && n_lanes <= num_interleaved_0,
        "at most 2^initial_k lanes"
    );
    assert_eq!(prover_data.codeword.plan().words(), block_len_0 * prover_data.row_words);
    assert!((n_lanes..=num_interleaved_0).contains(&prover_data.row_words));
    assert_eq!(
        prover_data.zk.is_some(),
        matches!(level0, Level0::Dense { .. }),
        "a zk opening is a zk-mode commitment's"
    );

    // Nothing is absorbed on entry. The commitment was bound by the `add_root` that
    // transmitted it, and the target is `sum_i lambda^i * claim_i` over claim values bound by their
    // own reads, with lambda drawn from the state: the state already determines both. Every caller
    // must therefore have transmitted its root before opening against it, which is what makes the
    // fold challenges depend on the commitment.
    //
    // The prover's messages never depend on the running claim; it is tracked only to check, in tests, that the
    // rounds keep it.
    let mut claim = target;
    // The prover's own checks, in tests: off for a forged opening, whose claim is not kept.
    #[allow(unused_mut)]
    let mut self_check = cfg!(test);

    // Level 0: its rounds run on the weight's terms, or, in zk mode, on the weight written out.
    let (mut rs, mut p, mut w, mut stack, padfold);
    match level0 {
        Level0::Lanes { witness, basis } => {
            assert_eq!(witness.len(), n_lanes * lane_block, "witness is whole lane blocks");
            // A rebuilding L0 open recomputes its rows from the stack, so that lives until then.
            let keep_stack = matches!(prover_data.codeword, Codeword::Nothing(..));
            let mut lanes = whir_lanes::LaneRounds::new(witness, basis, lane_block);
            rs = Vec::with_capacity(initial_k);
            for j in 0..initial_k {
                let _span = tracing::info_span!("Fold round", level = 0, round = j).entered();
                let msg = lanes.message();
                send_msg(ps, msg);
                let r = ps.sample();
                claim = RoundQuad::from_msg(msg, claim).eval(r);
                lanes.fold(r);
                rs.push(r);
            }
            (p, w, stack) = lanes.finish(keep_stack);
            padfold = Vec::new();
        }
        Level0::Dense {
            p: mut p0,
            w: mut w0,
            check,
        } => {
            assert_eq!(
                (p0.len(), w0.len()),
                (1 << log_n, 1 << log_n),
                "every lane, written out"
            );
            // `fold_rounds`, keeping the messages for the check.
            let mut sent = Vec::with_capacity(initial_k);
            rs = Vec::with_capacity(initial_k);
            let mut msg = round_msg_lsb(&p0, &w0);
            for j in 0..initial_k {
                let _span = tracing::info_span!("Fold round", level = 0, round = j).entered();
                send_msg(ps, msg);
                sent.push([msg.u_0, msg.u_2]);
                let r = ps.sample();
                claim = RoundQuad::from_msg(msg, claim).eval(r);
                if j + 1 < initial_k {
                    (p0, w0, msg) = fold_and_msg_lsb(&p0, &w0, r);
                } else {
                    (p0, w0) = (fold_lsb(&p0, r), fold_lsb(&w0, r));
                }
                rs.push(r);
            }
            if !check(&rs, &sent) {
                crate::zk_checks::note_rejection();
                ps.reject();
            }
            let zk = prover_data.zk.as_ref().expect("a zk-mode commitment");
            let folded = tracing::info_span!("Padding fold").in_scope(|| fold_pads(&zk.pads, config.padding, &rs));
            #[cfg(test)]
            let folded = match forge::apply(&mut p0, &w0, folded, &rs, config.log_inv_rates[0]) {
                Ok(honest) => honest,
                Err(forged) => {
                    self_check = false;
                    forged
                }
            };
            ps.add_scalars(&folded);
            (p, w, stack, padfold) = (p0, w0, Vec::new(), folded);
        }
    }
    let mut prover_data = Some(prover_data);
    let mut wtns_prev: Option<LigeroWitness> = None;

    for level in 0..=r {
        if level > 0 {
            (rs, claim) = fold_rounds(ps, &mut p, &mut w, claim, config.folds[level], level);
        }
        let mu = p.len().ilog2() as usize;
        assert_eq!(w.len(), p.len());
        let block_len = wtns_prev.as_ref().map_or(block_len_0, |wt| wt.block_len);

        if level == r {
            let _span = tracing::info_span!("Final level").entered();
            ps.add_scalars(&p);
            ps.grind(QUERY_GRINDING_BITS)?;
            let queries = sample_queries_ordered(ps, block_len, config.queries[level]);
            let wtns = wtns_prev.as_ref().expect("the final level is not level 0");
            let (rows, opening) = wtns.open(&queries);
            ps.add_merkle_opening(opening);
            if self_check {
                for (row, &q) in rows.chunks_exact(wtns.num_interleaved).zip(&queries) {
                    let at = novel_eval(&p, F64(q as u64));
                    assert_eq!(fold_row(row.iter().copied(), &rs), at, "final row {q}");
                }
            }
            let (end, f, b) = tracing::info_span!("Tail").in_scope(|| tail_sumcheck(ps, p, w, claim));
            if self_check {
                assert_eq!(end, f * b, "the rounds keep the running claim");
            }
            return Ok(());
        }

        // Commit the folded polynomial as the next level's message.
        let k_next = config.folds[level + 1];
        assert!(mu >= k_next);
        let span = tracing::info_span!("Commit", level = level + 1).entered();
        let wtns_next = ligero_commit_ext(&p, mu - k_next, k_next, config.log_inv_rates[level + 1]);
        drop(span);
        ps.add_root(&wtns_next.root());

        // Bind the next level's list before drawing this level's queries: one OOD point, then its value. The claim
        // stays pending until the level's batching challenge, which the query message draws last.
        let eq = eq_table(&ps.sample_vec(mu));
        let y = parallel::map_reduce(
            p.len().div_ceil(ROUND_CHUNK),
            || F192::ZERO,
            |t| {
                let at = t * ROUND_CHUNK..((t + 1) * ROUND_CHUNK).min(p.len());
                p[at.clone()].iter().zip(&eq[at]).map(|(&a, &b)| a * b).sum()
            },
            |a, b| a + b,
        );
        ps.add_scalar(y);

        ps.grind(QUERY_GRINDING_BITS)?;
        let queries = sample_queries_ordered(ps, block_len, config.queries[level]);
        let lambda = ps.sample();
        let weights = powers(lambda, queries.len());

        // The rows at the queries, lanes in fold order.
        let span = tracing::info_span!("Open", level).entered();
        let rows: Vec<F192> = match prover_data.take() {
            Some(ProverData {
                ntt,
                codeword,
                merkle_tree,
                zk: Some(zk),
                ..
            }) => {
                // The salted rows ([`commit_padded`]): the salt, then the lanes, codeword lane `t` being stack lane
                // `63 - t`.
                const SALT: usize = verifier::zk::SALT_WORDS;
                let row_words = SALT + num_interleaved_0;
                let group = merkle_tree.group_positions(&queries);
                let lanes = ntt.rows(&codeword, &[], &group);
                let mut group_rows = Vec::with_capacity(group.len() * row_words);
                for (&q, row) in group.iter().zip(lanes.chunks_exact(num_interleaved_0)) {
                    group_rows.extend_from_slice(&zk.salts[q * SALT..][..SALT]);
                    group_rows.extend_from_slice(row);
                }
                let image = |q| fetched_row(&group, &group_rows, row_words, q);
                let mut rows = Vec::with_capacity(queries.len() * num_interleaved_0);
                for &q in &queries {
                    rows.extend(image(q)[SALT..].iter().rev().map(|&k| F192::from(k)));
                }
                ps.add_merkle_opening(merkle_tree.open(&queries, row_words, row_words, &group_rows, image));
                rows
            }
            Some(prover_data) => {
                let l0_tree = &prover_data.merkle_tree;
                // The tree keeps no leaves: the rows of whole leaf groups are read back and rehashed.
                let row_words = prover_data.row_words;
                let group = l0_tree.group_positions(&queries);
                let group_rows = prover_data.ntt.rows(&prover_data.codeword, &stack, &group);
                let image = |q| &fetched_row(&group, &group_rows, row_words, q)[row_words - n_lanes..];
                // Lane `t` of the codeword is stack block `n_lanes-1-t`: reversing the image puts block `b` at index
                // `b`, and the absent lanes' zeros at the end.
                let mut rows = Vec::with_capacity(queries.len() * num_interleaved_0);
                for &q in &queries {
                    let zeros = std::iter::repeat_n(F192::ZERO, num_interleaved_0 - n_lanes);
                    rows.extend(image(q).iter().rev().map(|&k| F192::from(k)).chain(zeros));
                }
                ps.add_merkle_opening(l0_tree.open(&queries, row_words, num_interleaved_0, &group_rows, image));
                // Nothing reads the L0 codeword, its stack or its tree again.
                drop((prover_data, std::mem::take(&mut stack)));
                rows
            }
            None => {
                let (rows, opening) = wtns_prev.as_ref().expect("a committed level").open(&queries);
                ps.add_merkle_opening(opening);
                rows
            }
        };
        drop(span);

        // Each query claims the folded polynomial at its point, its row folded by the level's challenges.
        let span = tracing::info_span!("Induce", level).entered();
        // A padded level 0's rows also hold the padding's share, `M(x) padfold(x)`.
        let padding = (level == 0 && !padfold.is_empty()).then(|| PaddingShare::new(mu, block_len.ilog2() as usize));
        let values: Vec<F192> = rows
            .chunks_exact(1 << rs.len())
            .zip(&queries)
            .map(|(row, &q)| {
                let mut value = fold_row(row.iter().copied(), &rs);
                if let Some(padding) = &padding {
                    value += padding.at(&padfold, q);
                }
                if self_check {
                    let at = novel_eval(&p, F64(q as u64));
                    assert_eq!(value, at, "level {level}, row {q}");
                }
                value
            })
            .collect();
        let enforced = values.iter().zip(&weights).map(|(&v, &wt)| v * wt).sum();
        let basis = induce_basis_auto(mu, block_len.ilog2() as usize - mu, &queries, &weights);
        drop(span);
        let pending = [(eq, y), (basis, enforced)];
        tracing::info_span!("Glue", level).in_scope(|| glue(&mut w, &mut claim, pending, lambda));
        if self_check {
            assert_eq!(
                claim,
                p.iter().zip(&w).map(|(&a, &b)| a * b).sum(),
                "level {level} keeps the claim"
            );
        }

        wtns_prev = Some(wtns_next);
    }
    unreachable!("the final level returns")
}

/// A forger for the tests: it moves a polynomial `Delta` between a zk-mode opening's `padfold` and folded message, so
/// as to shift the opening's running claim after level 0's rounds.
#[cfg(test)]
pub(crate) mod forge {
    use super::*;
    use std::cell::RefCell;

    /// What the forger does to a zk-mode opening on this thread.
    #[derive(Clone, Debug)]
    pub(crate) struct Forge {
        /// The opening then proves its batched target plus `epsilon`, the first claim's weight being one.
        pub(crate) epsilon: F192,
        /// `Delta`'s direction in the novel basis: added to `padfold`, and `What_kappa(s)` times it to the folded
        /// message, so that every row in the subspace `What_kappa` vanishes on still folds to the folded message.
        pub(crate) direction: Vec<F192>,
    }

    thread_local! {
        static FORGE: RefCell<Option<Forge>> = const { RefCell::new(None) };
    }

    pub(crate) fn arm(forge: Forge) {
        FORGE.with(|f| *f.borrow_mut() = Some(forge));
    }

    /// The rounds' messages were the honest ones for a target `epsilon` lower, so the running claim is the honest one
    /// plus `epsilon prod_j fc_j`; the forger moves `<w, p>` by as much. `Err` holds a forged `padfold`.
    pub(super) fn apply(
        p: &mut [F192],
        w: &[F192],
        mut padfold: Vec<F192>,
        rounds: &[F192],
        rate: usize,
    ) -> Result<Vec<F192>, Vec<F192>> {
        let Some(forge) = FORGE.with(|f| f.borrow_mut().take()) else {
            return Ok(padfold);
        };
        let mu = w.len().ilog2() as usize;
        let slope: F192 = rounds.iter().copied().product();
        let shift = verifier::Subspace::new(mu).at(verifier::K(1 << (mu + rate)))[mu];
        let shift = F192::from(F64(shift.0));
        let moved: F192 = forge.direction.iter().zip(w).map(|(&d, &w)| w * d).sum();
        let t = slope * forge.epsilon * (shift * moved).inv();
        for (j, &d) in forge.direction.iter().enumerate() {
            padfold[j] += t * d;
            p[j] += shift * t * d;
        }
        Err(padfold)
    }
}

#[cfg(test)]
#[path = "whir_hiding.rs"]
mod hiding_tests;

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::stack_open::{RingSwitchOpen, StackClaim, open_batch_mixed_whir_stacked};
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use verifier::MIN_LOG_INV_RATE;

    /// At log_n = 18 the production profile's L0 has log_msg_cols = 12 and
    /// enough queries to trip the sparse transposed-NTT dispatch; the smaller
    /// shape stays on the dense path (cols < 12).
    #[test]
    fn induce_dispatch_follows_the_shape() {
        let pc = verifier::derive_config(18, MIN_LOG_INV_RATE).unwrap();
        assert!(
            induce_use_ntt_heuristic(18 - pc.folds[0], pc.log_inv_rates[0], pc.queries[0]),
            "shape must select the sparse transposed-NTT induce at L0"
        );
        let pc16 = verifier::derive_config(16, MIN_LOG_INV_RATE).unwrap();
        assert!(!induce_use_ntt_heuristic(
            16 - pc16.folds[0],
            pc16.log_inv_rates[0],
            pc16.queries[0]
        ));
    }

    /// Committing only the lanes that carry data must be indistinguishable from
    /// committing the whole `2^log_n` witness with an explicit zero tail: same
    /// root and the same transcript. Only the level-0 rows differ, by those
    /// lanes. The prover's own checks run on the way: every
    /// query value is the folded lane's, and every level keeps the running claim.
    #[test]
    fn truncated_lanes_match_an_explicit_zero_tail() {
        for (log_n, lanes) in [(16usize, &[1usize, 5, 64][..]), (18, &[5, 64][..])] {
            let pc = verifier::derive_config(log_n, MIN_LOG_INV_RATE).unwrap();
            let lane_block = 1usize << (log_n - pc.folds[0]);
            for &n_lanes in lanes {
                let mut rng = StdRng::seed_from_u64(0x5AFE + n_lanes as u64);
                let used = n_lanes * lane_block;
                let mut witness: Vec<F64> = (0..1usize << log_n).map(|_| rng.random()).collect();
                witness[used..].fill(F64::ZERO);
                // The first and the last committed lane, and the whole stack, whose weight reaches past them.
                let lane_vars = log_n - pc.folds[0];
                let claims: Vec<_> = [(0, lane_vars), (used - lane_block, lane_vars), (0, log_n)]
                    .into_iter()
                    .map(|(offset, vars)| {
                        let low_point: Vec<F192> = (0..vars).map(|_| rng.random()).collect();
                        let value = inner_product_base_ext(
                            &witness[offset..offset + (1 << vars)],
                            &primitives::multilinear::eq_table(&low_point),
                        );
                        StackClaim::Point {
                            offset,
                            low_point,
                            value,
                        }
                    })
                    .collect();
                let ring = RingSwitchOpen {
                    offset: 0,
                    claims: Vec::new(),
                };

                let prove = |msg: &[F64]| {
                    let (cm, pd) = commit(msg, log_n, pc.log_inv_rates[0]);
                    let mut ps = fiat_shamir_prover::ProverState::from_label(b"whir-test");
                    open_batch_mixed_whir_stacked(&mut ps, log_n, msg.to_vec(), pd, &pc, &claims, &ring).unwrap();
                    (cm.root, ps.sample())
                };
                assert_eq!(prove(&witness[..used]), prove(&witness), "n_lanes = {n_lanes}");
            }
        }
    }

    /// An opening that rebuilds the L0 rows from the stack, as above [`KEEP_CODEWORD_MAX_BYTES`], gives the proof of
    /// one that kept the codeword, at every rate, with padding lanes. At `log_n` 19 the plan rebuilds whatever the
    /// pool's size.
    #[test]
    fn rebuilt_rows_give_the_kept_codewords_proof() {
        if !primitives::REBUILD_OVER_STORE {
            return; // The commit keeps the whole codeword.
        }
        let (log_n, n_lanes) = (19, 43);
        for log_inv_rate in MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE {
            let pc = verifier::derive_config(log_n, log_inv_rate).unwrap();
            let mut rng = StdRng::seed_from_u64(0xC0DE + log_inv_rate as u64);
            let used = n_lanes << (log_n - pc.folds[0]);
            let witness: Vec<F64> = (0..used).map(|_| rng.random()).collect();
            let low_point: Vec<F192> = (0..log_n).map(|_| rng.random()).collect();
            let mut stack = witness.clone();
            stack.resize(1 << log_n, F64::ZERO);
            let value = inner_product_base_ext(&stack, &primitives::multilinear::eq_table(&low_point));
            let claims = [StackClaim::Point {
                offset: 0,
                low_point,
                value,
            }];
            let ring = RingSwitchOpen {
                offset: 0,
                claims: Vec::new(),
            };
            let prove = |max_keep| {
                let (cm, pd) = commit_keeping(&witness, log_n, pc.log_inv_rates[0], max_keep);
                assert_eq!(matches!(pd.codeword, Codeword::Nothing(..)), max_keep == 0);
                let mut ps = fiat_shamir_prover::ProverState::from_label(b"whir-test");
                open_batch_mixed_whir_stacked(&mut ps, log_n, witness.clone(), pd, &pc, &claims, &ring).unwrap();
                (cm.root, ps.into_proof())
            };
            assert_eq!(prove(0), prove(usize::MAX), "log_inv_rate = {log_inv_rate}");
        }
    }

    /// The sparse transposed-NTT induce must be byte-identical to the dense
    /// LCH-expansion induce. Covers a domain
    /// of a single window (`log_msg_cols` of 10 or less), and the ones of 2 to 6
    /// layers above the windows of the second pass (`log_msg_cols` 12 to 16).
    #[test]
    fn induce_via_ntt_matches_dense() {
        let mut rng = StdRng::seed_from_u64(9);
        for (log_msg_cols, log_inv_rate, n_queries) in [
            (12usize, 1usize, 130usize),
            (12, 2, 130),
            (6, 2, 40),
            (7, 3, 40),
            (14, 2, 130),
            (13, 3, 100),
            (16, 1, 130),
        ] {
            let block_len = 1usize << (log_msg_cols + log_inv_rate);
            // Distinct sorted query positions.
            let mut qs: Vec<usize> = Vec::new();
            let mut seen = std::collections::HashSet::new();
            while qs.len() < n_queries {
                let q = rng.random_range(0..block_len);
                if seen.insert(q) {
                    qs.push(q);
                }
            }
            qs.sort_unstable();
            let weights = powers(rng.random(), n_queries);
            let dense = induce_basis(log_msg_cols, &eval_sk_at_vks(log_msg_cols), &qs, &weights);
            let via_ntt = induce_basis_via_ntt(log_msg_cols, log_inv_rate, &qs, &weights);
            assert_eq!(dense, via_ntt, "basis_poly mismatch at log_msg_cols = {log_msg_cols}");
        }
    }

    /// After a level's folds, the folded polynomial at a domain point is the opened codeword row there folded by the
    /// level's challenges.
    #[test]
    fn folded_polynomial_matches_the_folded_codeword_rows() {
        let mut rng = StdRng::seed_from_u64(0xC0DE);
        for (k, mu, log_inv_rate) in [(1usize, 4usize, 1usize), (2, 6, 2), (4, 8, 1), (4, 10, 3)] {
            let f: Vec<F192> = (0..1 << (mu + k)).map(|_| rng.random()).collect();
            let wtns = ligero_commit_ext(&f, mu, k, log_inv_rate);
            let rs: Vec<F192> = (0..k).map(|_| rng.random()).collect();
            let p = rs.iter().fold(f, |p, &r| fold_ref(&p, r));
            let queries: Vec<usize> = (0..20).map(|_| rng.random_range(0..wtns.block_len)).collect();
            let (rows, _) = wtns.open(&queries);
            for (row, &q) in rows.chunks_exact(1 << k).zip(&queries) {
                let at = novel_eval(&p, F64(q as u64));
                assert_eq!(fold_row(row.iter().copied(), &rs), at, "k {k}, mu {mu}, position {q}");
            }
        }
    }

    /// Scalar `(u_0, u_2)` over adjacent pairs; a trailing odd element is ignored.
    pub(crate) fn msg_ref(f: &[F192], b: &[F192]) -> SumcheckMessage {
        let (mut u_0, mut u_2) = (F192::ZERO, F192::ZERO);
        for (p, q) in f.as_chunks::<2>().0.iter().zip(b.as_chunks::<2>().0.iter()) {
            u_0 += p[0] * q[0];
            u_2 += (p[0] + p[1]) * (q[0] + q[1]);
        }
        SumcheckMessage { u_0, u_2 }
    }

    /// Scalar fold of the adjacent pairs at `r`.
    pub(crate) fn fold_ref(x: &[F192], r: F192) -> Vec<F192> {
        x.as_chunks::<2>().0.iter().map(|&[a, b]| interp(a, b, r)).collect()
    }

    /// The adjacent-pair round kernels agree with scalar references, at the sizes the rounds run.
    #[test]
    fn adjacent_round_kernels_match_scalar() {
        let mut rng = StdRng::seed_from_u64(0xADD);
        let r = rng.random();
        for log in [1usize, 2, 3, 4, 5, 6, 8, 12, 13, 14] {
            let n = 1usize << log;
            let f: Vec<F192> = (0..n).map(|_| rng.random()).collect();
            let b: Vec<F192> = (0..n).map(|_| rng.random()).collect();
            assert_eq!(round_msg_lsb(&f, &b), msg_ref(&f, &b), "round_msg_lsb, n={n}");

            let (nb_ref, nf_ref) = (fold_ref(&b, r), fold_ref(&f, r));
            let (nf, nb, msg) = fold_and_msg_lsb(&f, &b, r);
            assert_eq!(
                (&nf, &nb, msg),
                (&nf_ref, &nb_ref, msg_ref(&nf_ref, &nb_ref)),
                "fold, n={n}"
            );
        }
    }

    /// `add_scaled` is `acc += s * v` at every length, remainders included.
    #[test]
    fn add_scaled_matches_scalar() {
        let mut rng = StdRng::seed_from_u64(0x5CA1E);
        let s = rng.random();
        for n in [1usize, 2, 7, 8, 9, 16, 18, 64, 4099] {
            let acc: Vec<F192> = (0..n).map(|_| rng.random()).collect();
            let v: Vec<F192> = (0..n).map(|_| rng.random()).collect();
            let mut got = acc.clone();
            add_scaled(&mut got, &v, s);
            let want: Vec<F192> = acc.iter().zip(&v).map(|(&a, &v)| a + s * v).collect();
            assert_eq!(got, want, "n={n}");
        }
    }
    fn to_e(v: F192) -> verifier::E {
        let [c0, c1, c2] = v.to_limbs();
        verifier::E::new(c0, c1, c2)
    }

    /// One claim per block of `blocks` (`2^log` words each, laid largest first from 0 on the plain stack), its point,
    /// its value and the verifier's form of it, on the zk stack's words.
    #[allow(clippy::type_complexity)]
    fn block_claims(
        rng: &mut StdRng,
        stack: &verifier::zk::ZkStack,
        blocks: &[(usize, usize)],
        data: &[F64],
    ) -> (Vec<StackClaim>, Vec<verifier::E>, Vec<(u64, Vec<verifier::E>)>) {
        let mut claims = Vec::new();
        let (mut values, mut points) = (Vec::new(), Vec::new());
        for &(offset, vars) in blocks {
            let low_point: Vec<F192> = (0..vars).map(|_| rng.random()).collect();
            let value = primitives::multilinear::mle_eval_par(&data[offset..][..1 << vars], &low_point);
            let offset = stack.physical(offset as u64) as usize;
            values.push(to_e(value));
            points.push((offset as u64, low_point.iter().map(|&v| to_e(v)).collect()));
            claims.push(StackClaim::Point {
                offset,
                low_point,
                value,
            });
        }
        (claims, values, points)
    }

    /// No ring-switched claims, and a map of zeros.
    fn no_ring() -> (RingSwitchOpen, crate::stack_open::RingMap) {
        let ring = RingSwitchOpen {
            offset: 0,
            claims: Vec::new(),
        };
        (
            ring,
            crate::stack_open::RingMap([F192::ZERO; crate::tensor_algebra::DEGREE_E]),
        )
    }

    /// A zk stack's commitment and opening verify, and refuse a wrong value, where the lane map moves the plain blocks
    /// around the uniform lanes and the key block grows the stack past the plain one's size: a block of half the plain
    /// stack, six blocks with a key block of five lanes, and a key block of three lanes in a run of four (the
    /// independent review's).
    #[test]
    fn a_zk_opening_round_trips_on_a_grown_stack() {
        let log_inv_rate = 2usize;
        let mut rng = StdRng::seed_from_u64(0xABCD);
        let cases: [(Vec<usize>, usize, usize); 3] = [
            (vec![15, 10], 16, 3000),
            (vec![14, 14, 13, 12, 10, 10], 16, 5000),
            (vec![12, 12], 16, 3 << 10),
        ];
        let mut grown = 0;
        for (blocks, plain_log, key_words) in cases {
            let stack = verifier::zk::zk_stack(&blocks, plain_log, key_words, log_inv_rate).unwrap();
            grown += usize::from(stack.stack_log > plain_log);
            let placed: usize = blocks.iter().map(|&b| 1usize << b).sum();
            let data: Vec<F64> = (0..placed).map(|_| rng.random()).collect();
            let keys: Vec<F64> = (0..key_words).map(|_| rng.random()).collect();
            let plain: Vec<(usize, usize)> = blocks
                .iter()
                .scan(0usize, |offset, &b| {
                    let at = *offset;
                    *offset += 1 << b;
                    Some((at, b))
                })
                .collect();
            let (claims, values, points) = block_claims(&mut rng, &stack, &plain, &data);
            let mut ps = ProverState::new([0; 4], [0; 4]);
            let mut zk_rng = verifier::zk::ZkStream::new([9; 32]);
            let committed = crate::stack_open::commit_zk(&mut ps, &data, &keys, &stack, log_inv_rate, &mut zk_rng);
            let (ring, map) = no_ring();
            crate::stack_open::open_zk(&mut ps, committed, &claims, &ring, map, |_| Vec::new()).unwrap();
            let proof = ps.into_proof();
            let verify = |values: &[verifier::E]| {
                verifier::verify_zk_point_opening(&proof, &stack, log_inv_rate, &points, values)
            };
            assert_eq!(verify(&values), Ok(()), "blocks {blocks:?}");
            let mut wrong = values.clone();
            wrong[1] += verifier::E::new(1, 0, 0);
            assert!(verify(&wrong).is_err(), "blocks {blocks:?}");
        }
        assert!(grown > 0, "a case grows the stack");
    }

    /// A zk-mode opening's level-0 check must pin `padfold` and the folded message apart (Lemma U): a forger that
    /// moves a polynomial `Delta` into `padfold` and `What_kappa(s) Delta` into the folded message keeps every row of
    /// the subspace `What_kappa` vanishes on, and moves the running claim to any value; the other rows refuse it, for
    /// `Delta = X_0`, a random `Delta` of a few coefficients and one as long as `padfold`, in the zk stack's one
    /// opening (`open_zk`, in the clear), on data moved around its uniform lanes and a key block.
    #[test]
    fn a_zk_opening_refuses_a_value_moved_between_its_parts() {
        let log_inv_rate = 2usize;
        let mut rng = StdRng::seed_from_u64(0xF09E);
        // Five lanes of data, one block spanning two lanes, and a key block.
        let lane_vars = 10;
        let stack = verifier::zk::zk_stack(&[lane_vars + 1, lane_vars + 1, lane_vars], 16, 3000, log_inv_rate).unwrap();
        assert_eq!(stack.stack_log, 16);
        let npad = verifier::derive_zk_config(stack.stack_log, log_inv_rate)
            .unwrap()
            .padding;
        let lane = 1usize << lane_vars;
        let data: Vec<F64> = (0..5 * lane).map(|_| rng.random()).collect();
        let keys: Vec<F64> = (0..3000).map(|_| rng.random()).collect();
        // A claim on the two-lane block and one on the last lane, both on the plain stack's words.
        let plain: Vec<(usize, usize)> = vec![(0, lane_vars + 1), (4 * lane, lane_vars)];
        let (claims, values, points) = block_claims(&mut rng, &stack, &plain, &data);
        let prove = |forge: Option<forge::Forge>| {
            let mut ps = ProverState::new([0; 4], [0; 4]);
            let mut zk_rng = verifier::zk::ZkStream::new([7; 32]);
            let committed = crate::stack_open::commit_zk(&mut ps, &data, &keys, &stack, log_inv_rate, &mut zk_rng);
            if let Some(forge) = forge {
                forge::arm(forge);
            }
            let (ring, map) = no_ring();
            // No key claims: the weight on the keys is zero, and the two key claims' powers go unused.
            crate::stack_open::open_zk(&mut ps, committed, &claims, &ring, map, |_| Vec::new()).unwrap();
            ps.into_proof()
        };
        let verify = |proof: &[u8], values: &[verifier::E]| {
            verifier::verify_zk_point_opening(proof, &stack, log_inv_rate, &points, values)
        };
        let epsilon = F192::from_limbs([3, 5, 7]);
        let mut forged_values = values.clone();
        forged_values[0] += to_e(epsilon);
        assert_eq!(verify(&prove(None), &values), Ok(()), "the honest opening");
        let mut random = |len: usize| (0..len).map(|_| rng.random()).collect::<Vec<F192>>();
        let directions = [vec![F192::ONE], random(INITIAL_FOLDING_FACTOR), random(npad)];
        for direction in directions {
            let len = direction.len();
            let forged = prove(Some(forge::Forge { epsilon, direction }));
            for values in [&values, &forged_values] {
                assert!(verify(&forged, values).is_err(), "Delta of {len} coefficients");
            }
        }
    }

    /// The padding multiplier `M(x) = What_kappa(x + s)`, `s = 2^log_domain`, from the verifier's subspace
    /// polynomials.
    pub(super) fn pad_factor(subspace: &verifier::Subspace, kappa: usize, log_domain: usize, x: usize) -> F64 {
        F64(subspace.at(verifier::K(x as u64 | 1 << log_domain))[kappa].0)
    }

    /// `What_i(x)`, `i <= kappa`, as words.
    pub(super) fn what_at(subspace: &verifier::Subspace, x: usize) -> Vec<F64> {
        subspace
            .at(verifier::K(x as u64))
            .into_iter()
            .map(|w| F64(w.0))
            .collect()
    }

    /// The rank over `K` of the rows of `m`, `K` matrices being rows of words.
    pub(super) fn rank(mut m: Vec<Vec<F64>>) -> usize {
        let mut rank = 0;
        for col in 0..m.first().map_or(0, Vec::len) {
            let Some(pivot) = (rank..m.len()).find(|&r| m[r][col] != F64::ZERO) else {
                continue;
            };
            m.swap(rank, pivot);
            let inv = m[rank][col].inv();
            let row = m[rank].clone();
            for (r, other) in m.iter_mut().enumerate() {
                if r != rank && other[col] != F64::ZERO {
                    let factor = other[col] * inv;
                    for (o, &v) in other.iter_mut().zip(&row) {
                        *o += factor * v;
                    }
                }
            }
            rank += 1;
        }
        rank
    }

    /// A padded lane's codeword is its plain one plus `What_kappa(x + s)` times the padding's novel-basis polynomial,
    /// at every point of the domain: the high-rate encode of the short padding message is its evaluation there. The
    /// row is behind its salt, and the leaf is the salted row.
    #[test]
    fn padded_codeword_adds_the_shifted_padding() {
        let mut rng = StdRng::seed_from_u64(0x9AD);
        let n_lanes = 1usize << INITIAL_FOLDING_FACTOR;
        let salt = verifier::zk::SALT_WORDS;
        for (log_n, log_inv_rate, npad) in [(16usize, 1usize, 60usize), (17, 2, 113), (16, 3, 5), (18, 4, 59)] {
            let kappa = log_n - INITIAL_FOLDING_FACTOR;
            let message: Vec<F64> = (0..n_lanes << kappa).map(|_| rng.random()).collect();
            let pads: Vec<F64> = (0..n_lanes * npad).map(|_| rng.random()).collect();
            let (_, plain) = commit_keeping(&message, log_n, log_inv_rate, usize::MAX);
            let log_domain = kappa + log_inv_rate;
            let salts: Vec<F64> = (0..salt << log_domain).map(|_| rng.random()).collect();
            let (root, padded) = commit_padded(&message, log_n, log_inv_rate, pads.clone(), salts.clone());
            let subspace = verifier::Subspace::new(kappa);
            let mut qs: Vec<usize> = (0..12).map(|_| rng.random_range(0..1usize << log_domain)).collect();
            qs.sort_unstable();
            qs.dedup();
            let plain_rows = plain.ntt.rows(&plain.codeword, &message, &qs);
            let padded_rows = padded.ntt.rows(&padded.codeword, &[], &qs);
            for (k, &q) in qs.iter().enumerate() {
                let what = what_at(&subspace, q);
                let factor = pad_factor(&subspace, kappa, log_domain, q);
                for t in 0..n_lanes {
                    // Lane t of a row is message block n_lanes - 1 - t.
                    let pad = &pads[(n_lanes - 1 - t) * npad..][..npad];
                    let at: F64 = pad.iter().enumerate().map(|(j, &c)| c * novel_x(j, &what)).sum();
                    assert_eq!(
                        padded_rows[k * n_lanes + t],
                        plain_rows[k * n_lanes + t] + factor * at,
                        "log_n {log_n}, row {q}, lane {t}"
                    );
                }
            }
            // The root is the salted rows' tree.
            let rows: Vec<F64> = (0..1usize << log_domain)
                .flat_map(|q| {
                    let lanes = padded.ntt.rows(&padded.codeword, &[], &[q]);
                    salts[salt * q..][..salt]
                        .iter()
                        .copied()
                        .chain(lanes)
                        .collect::<Vec<_>>()
                })
                .collect();
            let tree = merkle::MerkleBuilder::new(1 << log_domain, salt + n_lanes, salt + n_lanes, salt + n_lanes);
            tree.absorb(0, &rows);
            assert_eq!(tree.finish().root(), root.root, "log_n {log_n}");
        }
    }

    /// The padding hides a lane's opened symbols: at `q <= npad` distinct points, the map from the padding to the
    /// symbols is onto `K^q` (Lemma K'1's interpolation), so the symbols are uniform whatever the data. Every point has
    /// a nonzero factor, those in the subspace `What_kappa` vanishes on included; without the shift `s`, they would be
    /// unmasked.
    #[test]
    fn padding_maps_onto_the_opened_symbols() {
        for (log_n, log_inv_rate) in [(17usize, 1usize), (20, 2), (18, 4)] {
            let config = verifier::derive_zk_config(log_n, log_inv_rate).unwrap();
            let (npad, t) = (config.padding, config.queries[0]);
            let kappa = log_n - INITIAL_FOLDING_FACTOR;
            let log_domain = kappa + log_inv_rate;
            let subspace = verifier::Subspace::new(kappa);
            // The worst points: the first `t`, inside the subspace `What_kappa` vanishes on.
            let rows: Vec<Vec<F64>> = (0..t)
                .map(|q| {
                    let what = what_at(&subspace, q);
                    let factor = pad_factor(&subspace, kappa, log_domain, q);
                    assert_ne!(factor, F64::ZERO, "point {q}");
                    (0..npad).map(|j| factor * novel_x(j, &what)).collect()
                })
                .collect();
            assert_eq!(rank(rows), t, "log_n {log_n}, rate {log_inv_rate}");
        }
    }

    /// `X_j(x)`, Annex D's novel basis, from `What_i(x)`.
    pub(super) fn novel_x(j: usize, what: &[F64]) -> F64 {
        what.iter()
            .enumerate()
            .filter(|(i, _)| (j >> i) & 1 == 1)
            .fold(F64(1), |acc, (_, &w)| acc * w)
    }
}
