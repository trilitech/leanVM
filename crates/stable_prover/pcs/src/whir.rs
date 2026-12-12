// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! WHIR with affine folds (Annex B, protocol `fig:protocol`): the commitment to a stack of `K` words, and the opening
//! of one weighted claim on it.
//!
//! Level 0 commits `K` words; every challenge, round message, weight and folded lane is `E`, and a deeper level
//! commits its `E` lanes as two `K` words each. The encoding domains and their twiddles lie in `K`.
//!
//! The opening runs Annex B's levels. Level `i`
//!
//! 1. folds its lanes `ell_i` times (`FoldRounds`): level 0 on the weight's terms (`whir_lanes`), the
//!    deeper levels in the clear (`Dense`);
//! 2. below the last level, commits the folded lane's low part as the next level's message and sends its high part,
//!    sends the message's value at an OOD point, draws the queries and `lambda`, opens its own oracle at the queries,
//!    and adds the OOD and query claims' weights to the weight, the queries' by `induce_basis`;
//! 3. at the last level, sends the folded lane, opens its oracle at the queries, and closes with the tail sumcheck.

use fiat_shamir::merkle::Hash;
use primitives::field::{Acc8, F64, F128, F128x8, dot, powers};
use primitives::hash::OUT_LEN;
use primitives::multilinear::{eq_table, product_sumcheck};
use primitives::transcript::ProverState;

use crate::merkle::{LeafHasher, MerkleTree};
use crate::ntt::AdditiveNttF64;
use crate::whir_induce::induce_basis;
use crate::whir_lanes::LaneRounds;
use verifier::{
    FOLD_GRINDING_BITS, INITIAL_FOLDING_FACTOR, MIN_LOG_INV_RATE, OOD_GRINDING_BITS, QUERY_GRINDING_BITS, WhirConfig,
};

/// Elements a task of a parallel pass takes.
const CHUNK: usize = 1 << 12;

/// The pairs `(v[2q], v[2q + 1])` for the eight `q` from `q`, as their first and their second elements, zero past `v`.
fn pairs8(v: &[F128], q: usize) -> (F128x8, F128x8) {
    let at = |i: usize| v.get(i).copied().unwrap_or(F128::ZERO);
    let first = core::array::from_fn(|j| at(2 * (q + j)));
    let second = core::array::from_fn(|j| at(2 * (q + j) + 1));
    (F128x8::from_array(&first), F128x8::from_array(&second))
}

/// `interp(x[2q], x[2q + 1], r)` for every pair: the pooled SIMD form of [`fold`](primitives::multilinear::fold)
/// `(x, 1, r)`, for the large weight table.
fn fold_pairs(x: &[F128], r: F128) -> Vec<F128> {
    let r = F128x8::splat(r);
    crate::collect_chunks(x.len() / 2, |k| {
        let (lo, hi) = pairs8(x, 8 * k);
        (lo + r * (lo + hi)).to_array()
    })
}

/// [`dot`] with the pool.
fn dot_par(a: &[F128], b: &[F128]) -> F128 {
    assert_eq!(a.len(), b.len());
    let chunk = |t: usize| t * CHUNK..((t + 1) * CHUNK).min(a.len());
    parallel::map_reduce(
        a.len().div_ceil(CHUNK),
        || F128::ZERO,
        |t| dot(&a[chunk(t)], &b[chunk(t)]),
        |a, v| a + v,
    )
}

/// A committed oracle: its codeword, kept whole, a row per domain point, and the Merkle tree over the rows.
pub(crate) struct ProverData {
    codeword: Vec<F64>,
    /// The row's width. A level-0 leaf is `2^ell_0` `K` words, the last lane first: the committed lanes' row behind
    /// the others' zeros. A deeper level's row is its leaf: `E` lanes, lane 0 first, two words each.
    row_words: usize,
    tree: MerkleTree,
    /// A zk-mode level 0's paddings: `npad` words per committed lane, lane 0 first (`doc/zk-mode.md`, "Commit").
    /// Empty in a plain commitment.
    pads: Vec<F64>,
}

impl ProverData {
    fn row(&self, q: usize) -> &[F64] {
        &self.codeword[q * self.row_words..][..self.row_words]
    }

    fn block_len(&self) -> usize {
        self.codeword.len() / self.row_words
    }

    pub(crate) fn root(&self) -> Hash {
        self.tree.root()
    }

    /// The Merkle opening of the rows at `queries`.
    fn open(&self, queries: &[usize]) -> Vec<u8> {
        self.tree.open(queries, |q| self.row(q))
    }
}

/// Commit to the `K` message of a `2^log_n`-word stack: its leading lane blocks of
/// `2^(log_n - INITIAL_FOLDING_FACTOR)` words, zero past them, one codeword per lane, and a Merkle leaf per domain point
/// across the `2^INITIAL_FOLDING_FACTOR` lanes.
///
/// Only the lanes that carry data are encoded. The others' codewords are zero, and lane `t` of a row is message block
/// `n_lanes - 1 - t`, so the absent lanes' zeros lead the leaf, where their whole blocks of zeros are one sponge state
/// every leaf shares (Annex B, `sec:pcs-opt`).
pub(crate) fn commit(message: &[F64], log_n: usize, log_inv_rate: usize) -> ProverData {
    assert!(log_inv_rate >= MIN_LOG_INV_RATE && log_n > INITIAL_FOLDING_FACTOR);
    let log_rows = log_n - INITIAL_FOLDING_FACTOR;
    let n_lanes = message.len() >> log_rows;
    assert!(
        message.len() == n_lanes << log_rows && (1..=1 << INITIAL_FOLDING_FACTOR).contains(&n_lanes),
        "the message is whole lane blocks of the stack"
    );
    let log_domain = log_rows + log_inv_rate;
    let hasher = LeafHasher::new(n_lanes, 1 << INITIAL_FOLDING_FACTOR);
    let mut leaves = parallel::filled(1 << log_domain, [0u8; OUT_LEN]);
    let codeword = tracing::info_span!("NTT", kind = "base encode", log_domain, lanes = n_lanes).in_scope(|| {
        AdditiveNttF64::standard(log_domain).encode_lane_major(
            message,
            n_lanes,
            log_inv_rate,
            &mut leaves,
            |rows, out| hasher.hash(rows, out),
        )
    });
    let tree = tracing::info_span!("Merkle").in_scope(|| MerkleTree::from_leaves(leaves));
    ProverData {
        codeword,
        row_words: n_lanes,
        tree,
        pads: Vec::new(),
    }
}

/// [`commit`] with every lane padded (`doc/zk-mode.md`, "Commit"): lane `u`'s codeword at `x` is its plain one plus
/// `M(x) R_u(x)`, `M` the padding multiplier ([`verifier::zk_padding_factor`]), `R_u` the novel-basis polynomial of the `npad` words `pads[u npad..]`, `kappa` the
/// lane's variables and `s` the first basis element past the domain. Row `x`'s leaf is salted (`doc/zk-mode.md`, "The
/// salts"): the row is `salts[SALT_WORDS x..]` then the lanes, behind the absent lanes' zeros.
pub(crate) fn commit_padded(
    message: &[F64],
    log_n: usize,
    log_inv_rate: usize,
    pads: Vec<F64>,
    salts: &[F64],
) -> ProverData {
    let log_rows = log_n - INITIAL_FOLDING_FACTOR;
    let n_lanes = message.len() >> log_rows;
    assert!(
        message.len() == n_lanes << log_rows && (1..=1 << INITIAL_FOLDING_FACTOR).contains(&n_lanes),
        "the message is whole lane blocks of the stack"
    );
    let npad = pads.len() / n_lanes;
    assert!(pads.len() == n_lanes * npad && 0 < npad && npad <= 1 << log_rows);
    let log_domain = log_rows + log_inv_rate;
    let ntt = AdditiveNttF64::standard(log_domain);
    let mut codeword = tracing::info_span!("NTT", kind = "base encode", log_domain, lanes = n_lanes).in_scope(|| {
        ntt.encode_lane_major(
            message,
            n_lanes,
            log_inv_rate,
            &mut vec![(); 1 << log_domain],
            |_, _| {},
        )
    });
    // The paddings' codewords: a message of `2^p >= npad` words per lane, at the rate that fills the domain.
    let log_pad = npad.next_power_of_two().ilog2() as usize;
    let mut pad_message = vec![F64::ZERO; n_lanes << log_pad];
    for (lane, pad) in pad_message.chunks_exact_mut(1 << log_pad).zip(pads.chunks_exact(npad)) {
        lane[..npad].copy_from_slice(pad);
    }
    let padding = tracing::info_span!("NTT", kind = "padding encode", log_domain, lanes = n_lanes).in_scope(|| {
        ntt.encode_lane_major(
            &pad_message,
            n_lanes,
            log_domain - log_pad,
            &mut vec![(); 1 << log_domain],
            |_, _| {},
        )
    });
    // The multiplier `M(x) = prod_i What_i(x + s)`: each `What_i` is F_2-linear, its value at a point the sum of its
    // values at the point's bits.
    let subspace = verifier::Subspace::new(log_rows);
    let what = |x: u64| subspace.at(verifier::K(x));
    let bits: Vec<Vec<verifier::K>> = (0..log_domain).map(|j| what(1 << j)).collect();
    let shift = what(1 << log_domain);
    let zero = vec![verifier::K::ZERO; log_rows + 1];
    parallel::chunks_mut(&mut codeword, CHUNK * n_lanes, |i, rows| {
        for (r, row) in rows.chunks_exact_mut(n_lanes).enumerate() {
            let q = i * CHUNK + r;
            let mut at = zero.clone();
            for (_, bit) in bits.iter().enumerate().filter(|(j, _)| (q >> j) & 1 == 1) {
                for (a, &b) in at.iter_mut().zip(bit) {
                    *a = *a + b;
                }
            }
            let factor = F64(verifier::zk_padding_factor(&at, &shift).0);
            for (word, &pad) in row.iter_mut().zip(&padding[q * n_lanes..][..n_lanes]) {
                *word += factor * pad;
            }
        }
    });
    drop(padding);
    // Each row behind its salt.
    const SALT: usize = verifier::zk::SALT_WORDS;
    assert_eq!(salts.len(), SALT << log_domain, "a salt per leaf");
    let row_words = SALT + n_lanes;
    let mut salted = vec![F64::ZERO; row_words << log_domain];
    parallel::chunks_mut(&mut salted, CHUNK * row_words, |i, rows| {
        for (r, row) in rows.chunks_exact_mut(row_words).enumerate() {
            let q = i * CHUNK + r;
            row[..SALT].copy_from_slice(&salts[q * SALT..][..SALT]);
            row[SALT..].copy_from_slice(&codeword[q * n_lanes..][..n_lanes]);
        }
    });
    drop(codeword);
    let hasher = LeafHasher::new(row_words, SALT + (1 << INITIAL_FOLDING_FACTOR));
    let mut leaves = parallel::filled(1 << log_domain, [0u8; OUT_LEN]);
    tracing::info_span!("Leaves").in_scope(|| {
        parallel::chunks_mut(&mut leaves, CHUNK, |i, out| {
            hasher.hash(&salted[i * CHUNK * row_words..][..out.len() * row_words], out)
        })
    });
    let tree = tracing::info_span!("Merkle").in_scope(|| MerkleTree::from_leaves(leaves));
    ProverData {
        codeword: salted,
        row_words,
        tree,
        pads,
    }
}

/// Commit to a deeper level's `E` message, `2^log_msg_cols` rows of `2^log_lanes` lanes.
fn commit_ext(message: &[F128], log_msg_cols: usize, log_lanes: usize, log_inv_rate: usize) -> ProverData {
    assert_eq!(message.len(), 1 << (log_msg_cols + log_lanes));
    let (log_domain, row_words) = (log_msg_cols + log_inv_rate, 2 << log_lanes);
    let hasher = LeafHasher::new(row_words, row_words);
    let mut leaves = parallel::filled(1 << log_domain, [0u8; OUT_LEN]);
    let codeword =
        tracing::info_span!("NTT", kind = "extension encode", log_domain, lanes = 1 << log_lanes).in_scope(|| {
            let words = primitives::cast_slice(message);
            AdditiveNttF64::standard(log_domain).encode_rows(
                words,
                row_words,
                log_inv_rate,
                &mut leaves,
                |rows, out| hasher.hash(rows, out),
            )
        });
    let tree = tracing::info_span!("Merkle").in_scope(|| MerkleTree::from_leaves(leaves));
    ProverData {
        codeword,
        row_words,
        tree,
        pads: Vec::new(),
    }
}

/// The challenges of one fold round.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FoldChallenges {
    pub(crate) alpha: F128,
    pub(crate) beta: F128,
}

/// What a fold round sends, with `W_i` the weight on the lanes whose folded bit is `i`:
/// `[v_G, v_F, t_0, t_1] = [<W_0, G>, <W_0 + W_1, F>, <W_0, X F>, <W_1, X F>]`.
pub(crate) type FoldTable = [F128; 4];

/// A level's fold rounds: each pairs the lanes `F` (folded bit 0) and `G` (folded bit 1) and sends their
/// [`FoldTable`]; after `(alpha, beta)` the lanes become `P = G + (alpha + beta X) F`, one coefficient longer, and the
/// weight `W(alpha, .)`. The weight covers a lane's low `2^mu` coefficients only, and so do the inner products: the
/// low coefficients of `X F` depend only on those of `F`.
pub(crate) trait FoldRounds {
    fn table(&mut self) -> FoldTable;
    fn fold(&mut self, ch: &FoldChallenges);
}

/// Level 0's lanes and weight: once its rounds are done, the folded lane and the weight over its low coefficients.
pub(crate) trait Level0: FoldRounds {
    fn finish(self) -> (Vec<F128>, Vec<F128>);
}

impl Level0 for LaneRounds {
    fn finish(self) -> (Vec<F128>, Vec<F128>) {
        LaneRounds::finish(self)
    }
}

impl Level0 for Dense {
    fn finish(self) -> (Vec<F128>, Vec<F128>) {
        (self.f, self.w)
    }
}

/// Level `level`'s `k` fold rounds: each round's table, then `(alpha, beta)` after a grind. Returns the challenges.
fn fold_rounds(ps: &mut ProverState, lanes: &mut impl FoldRounds, level: usize, k: usize) -> Vec<FoldChallenges> {
    let mut challenges = Vec::with_capacity(k);
    for round in 0..k {
        let _span = tracing::info_span!("Fold round", level, round).entered();
        ps.add_scalars(&lanes.table());
        ps.grind(FOLD_GRINDING_BITS);
        let ch = FoldChallenges {
            alpha: ps.sample(),
            beta: ps.sample(),
        };
        lanes.fold(&ch);
        challenges.push(ch);
    }
    challenges
}

/// A deeper level's lanes and weight in the clear: coefficient `c` of lane `l` at `c * stride + l`, the lanes' low
/// coefficients then the high ones the level's folds have added, and the weight over the low ones. A round's pair `q`
/// is then `(F, G) = (f[2q], f[2q + 1])` under the weights `(w[2q], w[2q + 1])`.
pub(crate) struct Dense {
    pub(crate) f: Vec<F128>,
    pub(crate) w: Vec<F128>,
    pub(crate) stride: usize,
}

impl Dense {
    /// `X F` at pairs `q..q + 8`: coefficient `c` of `X` times lane `2m`, where pair `q` is `(c, m)`.
    fn xf8(&self, q: usize) -> F128x8 {
        let (f, s) = (&self.f, self.stride);
        F128x8::from_array(&core::array::from_fn(|j| {
            let (c, m) = ((q + j) / (s / 2), (q + j) % (s / 2));
            crate::xmul::x_coef(|i| f.get(i * s + 2 * m).copied().unwrap_or(F128::ZERO), c)
        }))
    }
}

impl FoldRounds for Dense {
    fn table(&mut self) -> FoldTable {
        assert!(self.stride >= 2 && self.stride.is_power_of_two());
        let low_pairs = self.w.len() / 2;
        parallel::map_reduce(
            low_pairs.div_ceil(CHUNK),
            || [F128::ZERO; 4],
            |t| {
                let mut acc = [Acc8::ZERO; 4];
                for q in (t * CHUNK..((t + 1) * CHUNK).min(low_pairs)).step_by(8) {
                    let ((f, g), (w0, w1), xf) = (pairs8(&self.f, q), pairs8(&self.w, q), self.xf8(q));
                    acc[0] += w0.mul_unreduced(g);
                    acc[1] += (w0 + w1).mul_unreduced(f);
                    acc[2] += w0.mul_unreduced(xf);
                    acc[3] += w1.mul_unreduced(xf);
                }
                acc.map(Acc8::sum)
            },
            |a, b| std::array::from_fn(|i| a[i] + b[i]),
        )
    }

    fn fold(&mut self, ch: &FoldChallenges) {
        let (alpha, beta) = (F128x8::splat(ch.alpha), F128x8::splat(ch.beta));
        // One column longer: `X F` reaches one coefficient past `F`.
        let pairs = (self.f.len() / self.stride + 1) * self.stride / 2;
        let f = crate::collect_chunks(pairs, |k| {
            let (f, g) = pairs8(&self.f, 8 * k);
            ((alpha.mul_unreduced(f) + beta.mul_unreduced(self.xf8(8 * k))).reduce() + g).to_array()
        });
        (self.f, self.w, self.stride) = (f, fold_pairs(&self.w, ch.alpha), self.stride / 2);
    }
}

/// The paddings (`npad` words per committed lane, lane 0 first) folded as the lanes are by `challenges`, one round
/// per lane variable: `npad + challenges.len()` coefficients.
fn fold_pads(pads: &[F64], npad: usize, challenges: &[FoldChallenges]) -> Vec<F128> {
    let stride = 1 << challenges.len();
    let mut f = vec![F128::ZERO; npad * stride];
    for (lane, pad) in pads.chunks_exact(npad).enumerate() {
        for (c, &word) in pad.iter().enumerate() {
            f[c * stride + lane] = F128::from(word);
        }
    }
    let mut dense = Dense {
        f,
        w: Vec::new(),
        stride,
    };
    for ch in challenges {
        dense.fold(ch);
    }
    dense.f
}

/// `count` query positions in `0..block_len` in transcript order, duplicates kept: each challenge `c_0 + c_1 y`, as
/// the integer `c_0 + 2^64 c_1`, gives `floor(128 / log_2(block_len))` of them, its runs of `log_2(block_len)` bits
/// from the low end, as `verifier`'s `whir.rs` reads them.
fn sample_queries(ps: &mut ProverState, block_len: usize, count: usize) -> Vec<usize> {
    let d = block_len.trailing_zeros() as usize;
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let word = u128::from(ps.sample());
        for j in 0..(128 / d).min(count - out.len()) {
            out.push((word >> (j * d)) as usize & (block_len - 1));
        }
    }
    out
}

/// Prove the weighted claim `<W, f>` on the stack `f` committed in `committed`, `level0` holding its lanes and the
/// weight `W` as terms. The caller has bound the commitment and every claim the weight batches.
pub(crate) fn open(ps: &mut ProverState, config: &WhirConfig, mut level0: impl Level0, committed: ProverData) {
    let levels = config.folds.len();
    let lane_challenges = fold_rounds(ps, &mut level0, 0, config.folds[0]);
    // `p`: the folded lane `P`, its `2^mu` low coefficients then the high ones; `w`: the weight over the low ones.
    let (mut p, mut w) = level0.finish();
    if !committed.pads.is_empty() {
        let padfold = tracing::info_span!("Padding fold")
            .in_scope(|| fold_pads(&committed.pads, config.padding, &lane_challenges));
        #[cfg(test)]
        let padfold = forge::apply(&mut p, &w, padfold, &lane_challenges, config.log_inv_rates[0]);
        // A zk-mode opening's target is hidden: its running claim after the lane fold is revealed, `<w, P_low>`
        // (`doc/zk-mode.md`, "The revealed claim").
        ps.add_scalar(dot_par(&p[..w.len()], &w));
        ps.add_scalars(&padfold);
    }
    let mut oracle = committed;
    for level in 0..levels {
        if level > 0 {
            let mut dense = Dense {
                f: p,
                w,
                stride: 1 << config.folds[level],
            };
            fold_rounds(ps, &mut dense, level, config.folds[level]);
            (p, w) = (dense.f, dense.w);
        }
        let mu = w.len().ilog2() as usize;
        let block_len = oracle.block_len();

        if level == levels - 1 {
            let _span = tracing::info_span!("Final level").entered();
            ps.add_scalars(&p);
            ps.grind(QUERY_GRINDING_BITS);
            let queries = sample_queries(ps, block_len, config.queries[level]);
            ps.add_merkle_opening(oracle.open(&queries));
            p.truncate(1 << mu);
            tracing::info_span!("Tail").in_scope(|| product_sumcheck(ps, p, w, 1, F128::ONE));
            return;
        }

        // (commit) The low part is the next level's message, and the high part is sent.
        let high = p.split_off(1 << mu);
        let k = config.folds[level + 1];
        let next = tracing::info_span!("Commit", level = level + 1)
            .in_scope(|| commit_ext(&p, mu - k, k, config.log_inv_rates[level + 1]));
        ps.add_root(&next.root());
        ps.add_scalars(&high);

        // (ood) The message's value at a point the next level's list is bound by.
        ps.grind(OOD_GRINDING_BITS);
        let eq = eq_table(&ps.sample_vec(mu));
        ps.add_scalar(dot_par(&p, &eq));

        // (query) The queries and lambda, one message; then the oracle's rows there.
        ps.grind(QUERY_GRINDING_BITS);
        let queries = sample_queries(ps, block_len, config.queries[level]);
        let lambda = ps.sample();
        ps.add_merkle_opening(oracle.open(&queries));
        oracle = next;

        // (next level) `W += lambda eq(z, .) + sum_q lambda^(q+2) W_(x_q)`.
        let scalars = &powers(lambda, queries.len() + 2)[2..];
        let induced = tracing::info_span!("Induce", level).in_scope(|| induce_basis(mu, &queries, scalars));
        parallel::chunks_mut(&mut w, CHUNK, |i, w| {
            let at = i * CHUNK;
            for (j, w) in w.iter_mut().enumerate() {
                *w += lambda * eq[at + j] + induced[at + j];
            }
        });
    }
}

/// A forger for the tests: it moves a polynomial `Delta` between a zk-mode opening's high part, `padfold` and low
/// part, so as to shift the opening's running claim after the lane fold.
#[cfg(test)]
pub(crate) mod forge {
    use super::*;
    use std::cell::RefCell;

    /// What the forger does to a zk-mode opening on this thread, after `skip` others.
    #[derive(Clone, Debug)]
    pub(crate) struct Forge {
        /// The opening then proves its batched target plus `epsilon`, the first claim's weight being one.
        pub(crate) epsilon: F128,
        /// `Delta`'s direction in the novel basis: added to `padfold` whole, and its first `INITIAL_FOLDING_FACTOR`
        /// coefficients to the high part, `What_mu(s)` times them to the low part.
        pub(crate) direction: Vec<F128>,
        pub(crate) skip: usize,
    }

    thread_local! {
        static FORGE: RefCell<Option<Forge>> = const { RefCell::new(None) };
    }

    pub(crate) fn arm(forge: Forge) {
        FORGE.with(|f| *f.borrow_mut() = Some(forge));
    }

    /// Before `3193114e28`'s fix, with `direction` of the high part's length, every level-0 row still folds to the
    /// low part at its point, while `<w, low>` moves by `slope * epsilon`.
    pub(super) fn apply(
        p: &mut [F128],
        w: &[F128],
        mut padfold: Vec<F128>,
        rounds: &[FoldChallenges],
        rate: usize,
    ) -> Vec<F128> {
        let Some(forge) = FORGE.with(|f| {
            let mut f = f.borrow_mut();
            match f.as_mut() {
                Some(forge) if forge.skip > 0 => {
                    forge.skip -= 1;
                    None
                }
                _ => f.take(),
            }
        }) else {
            return padfold;
        };
        let mu = w.len().ilog2() as usize;
        let k = INITIAL_FOLDING_FACTOR.min(forge.direction.len());
        let slope: F128 = rounds.iter().map(|ch| ch.alpha).product();
        let shift = verifier::Subspace::new(mu).at(verifier::K(1 << (mu + rate)))[mu];
        let shift = F128::from(F64(shift.0));
        let moved: F128 = (0..k).map(|j| w[j] * forge.direction[j]).sum();
        let t = slope * forge.epsilon * (shift * moved).inv();
        for (j, &d) in forge.direction.iter().enumerate() {
            padfold[j] += t * d;
            if j < k {
                p[(1 << mu) + j] += t * d;
                p[j] += shift * t * d;
            }
        }
        padfold
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stack_open::{RingSwitchOpen, StackClaim, commit, open};
    use crate::whir_induce::novel_basis_at;
    use crate::whir_induce::tests::novel_sum_at;
    use primitives::multilinear::fold;
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use verifier::Subspace;

    /// Committing only the lanes that carry data is indistinguishable from committing the whole `2^log_n` witness
    /// with an explicit zero tail: the same transcript, root included. Only the level-0 rows differ, by those lanes.
    #[test]
    fn truncated_lanes_match_an_explicit_zero_tail() {
        for (log_n, lanes) in [(16usize, &[1usize, 5, 64][..]), (18, &[5, 64][..])] {
            let lane_vars = log_n - INITIAL_FOLDING_FACTOR;
            let lane_block = 1usize << lane_vars;
            for &n_lanes in lanes {
                let mut rng = StdRng::seed_from_u64(0x5AFE + n_lanes as u64);
                let used = n_lanes * lane_block;
                let mut witness: Vec<F64> = (0..1usize << log_n).map(|_| rng.random()).collect();
                witness[used..].fill(F64::ZERO);
                // The first and the last committed lane, and the whole stack, whose weight reaches past them.
                let claims: Vec<_> = [(0, lane_vars), (used - lane_block, lane_vars), (0, log_n)]
                    .into_iter()
                    .map(|(offset, vars)| StackClaim {
                        offset,
                        low_point: (0..vars).map(|_| rng.random()).collect(),
                    })
                    .collect();
                let ring = RingSwitchOpen {
                    offset: 0,
                    points: Vec::new(),
                };
                let prove = |msg: &[F64]| {
                    let mut ps = ProverState::from_label(b"whir-test");
                    let committed = commit(&mut ps, msg, log_n, MIN_LOG_INV_RATE);
                    open(&mut ps, committed, msg.to_vec(), &claims, &ring);
                    ps.sample()
                };
                assert_eq!(prove(&witness[..used]), prove(&witness), "n_lanes = {n_lanes}");
            }
        }
    }

    /// A zk-mode opening's level-0 check must pin the high part and `padfold` apart. The review of `3193114e28` found
    /// that moving a polynomial `Delta` of the high part's degree into both, and `What_mu(s) Delta` into the low part,
    /// left every corrected row unchanged while it moved the running claim, so the opening proved any value
    /// (`dfac8660b2` shows it accepted). With the padding multiplier of degree `2^mu + 6` the move changes the rows:
    /// refused, for `Delta = X_0`, a random `Delta` of the high part's degree, and a random `Delta` as long as
    /// `padfold`, in the stack's opening (point claims) and in the key commitment's (`open_dense`).
    #[test]
    fn a_zk_opening_refuses_a_value_moved_between_its_parts() {
        let (log_n, log_inv_rate, data_lanes) = (16usize, 2usize, 5usize);
        let stack = verifier::zk::zk_stack(log_n, data_lanes, log_inv_rate).unwrap();
        let npad = verifier::derive_zk_config(stack.stack_log, log_inv_rate)
            .unwrap()
            .padding;
        let lane = 1usize << (stack.stack_log - INITIAL_FOLDING_FACTOR);
        let mut rng = StdRng::seed_from_u64(0xF09E);
        let data: Vec<F64> = (0..data_lanes * lane).map(|_| rng.random()).collect();
        let claims: Vec<StackClaim> = [(0, lane.ilog2() as usize + 1), (2 * lane, lane.ilog2() as usize)]
            .into_iter()
            .map(|(offset, vars)| StackClaim {
                offset,
                low_point: (0..vars).map(|_| rng.random()).collect(),
            })
            .collect();
        let to_e = |v: F128| {
            let [c0, c1] = v.to_limbs();
            verifier::E::new(c0, c1)
        };
        let values: Vec<verifier::E> = claims
            .iter()
            .map(|claim| {
                let slice = &data[claim.offset..][..1 << claim.low_point.len()];
                to_e(primitives::multilinear::mle_eval_par(slice, &claim.low_point))
            })
            .collect();
        let points: Vec<(u64, Vec<verifier::E>)> = claims
            .iter()
            .map(|claim| (claim.offset as u64, claim.low_point.iter().map(|&v| to_e(v)).collect()))
            .collect();
        // The same claims as dense weights, for the key commitment's opening.
        let dense: Vec<Vec<F128>> = claims
            .iter()
            .map(|claim| {
                let mut weight = vec![F128::ZERO; data.len()];
                let eq = eq_table(&claim.low_point);
                weight[claim.offset..][..eq.len()].copy_from_slice(&eq);
                weight
            })
            .collect();
        let prove = |forge: Option<forge::Forge>, key_opening: bool| {
            let mut ps = ProverState::new([0; 4], [0; 4]);
            let mut zk_rng = verifier::zk::ZkStream::new([7; 32]);
            let committed = crate::stack_open::commit_zk(&mut ps, &data, stack, log_inv_rate, &mut zk_rng);
            if let Some(forge) = forge {
                forge::arm(forge);
            }
            if key_opening {
                crate::stack_open::open_dense(&mut ps, committed, &dense);
            } else {
                let ring = RingSwitchOpen {
                    offset: 0,
                    points: Vec::new(),
                };
                open(&mut ps, committed, data.clone(), &claims, &ring);
            }
            ps.into_proof()
        };
        let verify = |proof: &[u8], values: &[verifier::E], key_opening: bool| {
            verifier::verify_zk_point_opening(proof, stack, log_inv_rate, &points, values, !key_opening)
        };
        let epsilon = F128::from_limbs([3, 5]);
        let mut forged_values = values.clone();
        forged_values[0] += to_e(epsilon);
        let mut random = |len: usize| (0..len).map(|_| rng.random()).collect::<Vec<F128>>();
        let directions = [
            vec![F128::ONE],
            random(INITIAL_FOLDING_FACTOR),
            random(npad + INITIAL_FOLDING_FACTOR),
        ];
        for key_opening in [false, true] {
            assert_eq!(
                verify(&prove(None, key_opening), &values, key_opening),
                Ok(()),
                "the honest opening"
            );
            for direction in &directions {
                let forge = forge::Forge {
                    epsilon,
                    direction: direction.clone(),
                    skip: 0,
                };
                let forged = prove(Some(forge), key_opening);
                for values in [&values, &forged_values] {
                    assert!(
                        verify(&forged, values, key_opening).is_err(),
                        "key opening {key_opening}, Delta of {} coefficients",
                        direction.len()
                    );
                }
            }
        }
    }

    /// The padding multiplier `M(x) = What_kappa(x + s) What_1(x + s) What_2(x + s)`, `s = 2^log_domain`, as
    /// direct products of the verifier's subspace polynomials.
    pub(super) fn pad_factor(subspace: &Subspace, kappa: usize, log_domain: usize, x: usize) -> F64 {
        let what = subspace.at(verifier::K(x as u64 | 1 << log_domain));
        F64((what[kappa] * what[1] * what[2]).0)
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
    /// at every point of the domain: the high-rate encode of the short padding message is its evaluation there.
    #[test]
    fn padded_codeword_adds_the_shifted_padding() {
        let mut rng = StdRng::seed_from_u64(0x9AD);
        for (log_n, log_inv_rate, n_lanes, npad) in
            [(16usize, 1usize, 3usize, 60usize), (17, 2, 8, 113), (16, 3, 64, 5)]
        {
            let kappa = log_n - INITIAL_FOLDING_FACTOR;
            let message: Vec<F64> = (0..n_lanes << kappa).map(|_| rng.random()).collect();
            let pads: Vec<F64> = (0..n_lanes * npad).map(|_| rng.random()).collect();
            let plain = super::commit(&message, log_n, log_inv_rate);
            let log_domain = kappa + log_inv_rate;
            let salts: Vec<F64> = (0..verifier::zk::SALT_WORDS << log_domain)
                .map(|_| rng.random())
                .collect();
            let padded = commit_padded(&message, log_n, log_inv_rate, pads.clone(), &salts);
            let subspace = Subspace::new(kappa);
            for q in (0..12).map(|_| rng.random_range(0..1usize << log_domain)) {
                let what = novel_basis_at(&subspace, q);
                let factor = pad_factor(&subspace, kappa, log_domain, q);
                for t in 0..n_lanes {
                    // Lane t of a row is message block n_lanes - 1 - t.
                    let pad = &pads[(n_lanes - 1 - t) * npad..][..npad];
                    let pad: Vec<F128> = pad.iter().map(|&w| F128::from(w)).collect();
                    let want = F128::from(plain.row(q)[t]) + novel_sum_at(&pad, &what).mul_base(factor);
                    let salt = verifier::zk::SALT_WORDS;
                    assert_eq!(
                        F128::from(padded.row(q)[salt + t]),
                        want,
                        "log_n {log_n}, row {q}, lane {t}"
                    );
                }
                assert_eq!(
                    padded.row(q)[..verifier::zk::SALT_WORDS],
                    salts[verifier::zk::SALT_WORDS * q..][..verifier::zk::SALT_WORDS]
                );
            }
        }
    }

    /// The padding hides a lane's opened symbols: at `t <= npad - 2` distinct points, the map from the padding to the
    /// symbols is onto `K^t`, so the symbols are uniform whatever the data. Every point has a nonzero factor, those in
    /// the subspace `What_kappa` vanishes on included; without the shift `s`, they would be unmasked.
    #[test]
    fn padding_maps_onto_the_opened_symbols() {
        for (log_n, log_inv_rate) in [(17usize, 1usize), (20, 2), (18, 4)] {
            let config = verifier::derive_zk_config(log_n, log_inv_rate).unwrap();
            let (npad, t) = (config.padding, config.queries[0]);
            let kappa = log_n - INITIAL_FOLDING_FACTOR;
            let log_domain = kappa + log_inv_rate;
            let subspace = Subspace::new(kappa);
            // The worst points: the first `t`, inside the subspace `What_kappa` vanishes on.
            let rows: Vec<Vec<F64>> = (0..t)
                .map(|q| {
                    let what = novel_basis_at(&subspace, q);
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

    /// The random group makes the folded lane uniform: the fold weights of its four lanes span `E` over `K`, so the
    /// map from the group's words to a coefficient of the folded lane is onto `E` (rank 2 over `K`). One uniform lane
    /// masks it only along a line (rank 1), the control.
    #[test]
    fn random_group_spans_the_folded_lane() {
        let mut rng = StdRng::seed_from_u64(0x6209);
        let rounds: Vec<FoldChallenges> = (0..INITIAL_FOLDING_FACTOR).map(|_| challenges(&mut rng)).collect();
        let lanes = 1usize << INITIAL_FOLDING_FACTOR;
        // The image of the word at coefficient 0 of `lane` on the folded lane's coefficient 0, as its two limbs.
        let image = |lane: usize| {
            let mut f = vec![F128::ZERO; 4 * lanes];
            f[lane] = F128::ONE;
            let mut dense = Dense {
                f,
                w: Vec::new(),
                stride: lanes,
            };
            for ch in &rounds {
                dense.fold(ch);
            }
            [F64(dense.f[0].c0), F64(dense.f[0].c1)]
        };
        let group = 4 * 5;
        let columns: Vec<[F64; 2]> = (group..group + 4).map(image).collect();
        let transpose = |cols: &[[F64; 2]]| (0..2).map(|i| cols.iter().map(|c| c[i]).collect()).collect::<Vec<_>>();
        assert_eq!(rank(transpose(&columns)), 2, "the group");
        assert_eq!(rank(transpose(&columns[3..])), 1, "one lane");
    }

    fn challenges(rng: &mut impl Rng) -> FoldChallenges {
        FoldChallenges {
            alpha: rng.random(),
            beta: rng.random(),
        }
    }

    /// A dense round's table is the four inner products over the low columns, written out lane by lane, and its fold
    /// is `G + alpha F + beta X F` over every column and the weight's interpolation at `alpha`.
    #[test]
    fn dense_round_matches_the_direct_inner_products() {
        let mut rng = StdRng::seed_from_u64(0xF01D);
        for (log_stride, mu, high) in [
            (1usize, 0usize, 0usize),
            (1, 3, 2),
            (2, 5, 0),
            (3, 4, 3),
            (4, 9, 1),
            (4, 12, 5),
        ] {
            let (s, low) = (1usize << log_stride, 1usize << mu);
            let n_cols = low + high;
            let mut dense = Dense {
                f: (0..n_cols * s).map(|_| rng.random()).collect(),
                w: (0..low * s).map(|_| rng.random()).collect(),
                stride: s,
            };
            let ch = challenges(&mut rng);
            let lane = |v: &[F128], l: usize, cols: usize| (0..cols).map(|c| v[c * s + l]).collect::<Vec<_>>();
            let mut want = [F128::ZERO; 4];
            let mut folded = Vec::new();
            for m in 0..s / 2 {
                let (f, g) = (lane(&dense.f, 2 * m, n_cols), lane(&dense.f, 2 * m + 1, n_cols));
                let (w0, w1) = (lane(&dense.w, 2 * m, low), lane(&dense.w, 2 * m + 1, low));
                let xf: Vec<F128> = (0..=n_cols).map(|c| crate::xmul::x_at(&f, c)).collect();
                let ip = |w: &[F128], v: &[F128]| w.iter().zip(v).map(|(&a, &b)| a * b).sum::<F128>();
                for (s, v) in want
                    .iter_mut()
                    .zip([ip(&w0, &g), ip(&w0, &f) + ip(&w1, &f), ip(&w0, &xf), ip(&w1, &xf)])
                {
                    *s += v;
                }
                let at = |v: &[F128], c: usize| v.get(c).copied().unwrap_or(F128::ZERO);
                folded.push(
                    (0..=n_cols)
                        .map(|c| at(&g, c) + ch.alpha * at(&f, c) + ch.beta * xf[c])
                        .collect::<Vec<_>>(),
                );
            }
            let w_want = fold(&dense.w, 1, ch.alpha);
            assert_eq!(dense.table(), want, "table, stride {s}, mu {mu}, high {high}");
            dense.fold(&ch);
            let f_want: Vec<F128> = (0..(n_cols + 1) * s / 2)
                .map(|i| folded[i % (s / 2)][i / (s / 2)])
                .collect();
            assert_eq!(dense.f, f_want, "lanes, stride {s}, mu {mu}, high {high}");
            assert_eq!(dense.w, w_want, "weight, stride {s}, mu {mu}, high {high}");
            assert_eq!(dense.stride, s / 2);
        }
    }

    /// After a level's folds, the folded lane at a domain point is the codeword's row there folded by the level's
    /// challenges.
    #[test]
    fn folded_lane_matches_the_folded_codeword_rows() {
        let mut rng = StdRng::seed_from_u64(0xC0DE);
        for (k, mu, log_inv_rate) in [(1usize, 4usize, 1usize), (2, 6, 2), (4, 8, 1), (4, 10, 3)] {
            let f: Vec<F128> = (0..1 << (mu + k)).map(|_| rng.random()).collect();
            let oracle = commit_ext(&f, mu, k, log_inv_rate);
            let mut dense = Dense {
                f,
                w: (0..1 << (mu + k)).map(|_| rng.random()).collect(),
                stride: 1 << k,
            };
            let rounds: Vec<_> = (0..k).map(|_| challenges(&mut rng)).collect();
            for ch in &rounds {
                dense.fold(ch);
            }
            let p = dense.f;
            assert_eq!(p.len(), (1 << mu) + k);
            for q in (0..20).map(|_| rng.random_range(0..oracle.block_len())) {
                let x = F64(q as u64);
                // The row's lanes, lane 0 first, two words each, folded pairwise round by round.
                let lanes = oracle.row(q).as_chunks::<2>().0.iter();
                let mut vals: Vec<F128> = lanes.map(|&[lo, hi]| F128::new(lo.0, hi.0)).collect();
                for ch in &rounds {
                    let pairs = vals.as_chunks::<2>().0.iter();
                    vals = pairs.map(|&[f, g]| g + (ch.alpha + ch.beta.mul_base(x)) * f).collect();
                }
                let want = novel_sum_at(&p, &novel_basis_at(&Subspace::new(mu + 1), q));
                assert_eq!(vals, [want], "k {k}, mu {mu}, position {q}");
            }
        }
    }

    /// A model of what a zk-mode level 0 reveals of the stack before its queries, linear in the stack: the six
    /// lane-fold tables, the folded lane `f^(1)` (low then high coefficients), the group claim's value `mu` (when
    /// `group_claim`) and the OOD answer, as `K` coordinates. The stack has `n` committed lanes of `2^kappa` words; the
    /// random group is the lanes `group`; the batched weight is random on the data lanes (the claims'), plus the OOD
    /// claim's `eq(z_0, .)` everywhere and, with `group_claim`, the group claim's `eq(p, .)` on the group's words. The
    /// paddings do not enter these values. Returns the columns for the group's words and for the data words.
    struct LevelZero {
        group: Vec<Vec<F64>>,
        data: Vec<Vec<F64>>,
        lane: usize,
    }

    const TABLE_WORDS: usize = 2 * 4 * INITIAL_FOLDING_FACTOR;

    impl LevelZero {
        fn new(kappa: usize, n: usize, group: &[usize], group_claim: bool, rng: &mut StdRng) -> Self {
            let mut e = || F128::from_limbs([rng.random(), rng.random()]);
            let (lane, lanes) = (1usize << kappa, 1usize << INITIAL_FOLDING_FACTOR);
            let group_words: Vec<usize> = group.iter().flat_map(|&g| g * lane..(g + 1) * lane).collect();
            let in_group = |i: usize| group.contains(&(i / lane));
            let z0: Vec<F128> = (0..kappa + INITIAL_FOLDING_FACTOR).map(|_| e()).collect();
            let p: Vec<F128> = (0..kappa + 2).map(|_| e()).collect();
            let (lambda_ood, lambda_group) = (e(), e());
            let challenges: Vec<FoldChallenges> = (0..INITIAL_FOLDING_FACTOR)
                .map(|_| FoldChallenges { alpha: e(), beta: e() })
                .collect();
            let (eq_z0, eq_p) = (eq_table(&z0), eq_table(&p));
            let mut weight: Vec<F128> = (0..lane * lanes)
                .map(|i| if i < n * lane && !in_group(i) { e() } else { F128::ZERO })
                .collect();
            for (w, &q) in weight.iter_mut().zip(&eq_z0) {
                *w += lambda_ood * q;
            }
            if group_claim {
                for (&i, &q) in group_words.iter().zip(&eq_p) {
                    weight[i] += lambda_group * q;
                }
            }
            let transpose = |v: &dyn Fn(usize) -> F128| -> Vec<F128> {
                (0..lane * lanes).map(|i| v(i % lanes * lane + i / lanes)).collect()
            };
            let w = transpose(&|i| weight[i]);
            let column = |i: usize| {
                let mut stack = vec![F128::ZERO; lane * lanes];
                stack[i] = F128::ONE;
                let mut dense = Dense {
                    f: transpose(&|j| stack[j]),
                    w: w.clone(),
                    stride: lanes,
                };
                let mut revealed = Vec::new();
                for ch in &challenges {
                    revealed.extend(dense.table());
                    dense.fold(ch);
                }
                revealed.extend(&dense.f);
                if group_claim {
                    let at = group_words.iter().position(|&g| g == i);
                    revealed.push(at.map_or(F128::ZERO, |k| eq_p[k]));
                }
                revealed.push(eq_z0[i]);
                revealed
                    .iter()
                    .flat_map(|v| v.to_limbs().map(F64))
                    .collect::<Vec<F64>>()
            };
            Self {
                group: group_words.iter().map(|&i| column(i)).collect(),
                data: (0..n * lane).filter(|&i| !in_group(i)).map(column).collect(),
                lane,
            }
        }

        /// The ranks over `K` of the revealed words in `rows`, as a function of the group alone and of the group and
        /// the data: equal when the group masks every data dependence (the values are then uniform on a set that
        /// does not depend on the data), the difference the `K` words of the data they reveal otherwise.
        fn ranks(&self, rows: std::ops::Range<usize>) -> (usize, usize) {
            let cut = |cols: &[Vec<F64>]| -> Vec<Vec<F64>> { cols.iter().map(|c| c[rows.clone()].to_vec()).collect() };
            let both: Vec<Vec<F64>> = cut(&self.group).into_iter().chain(cut(&self.data)).collect();
            (rank(cut(&self.group)), rank(both))
        }

        fn tables(&self) -> std::ops::Range<usize> {
            0..TABLE_WORDS
        }

        fn f1_high(&self) -> std::ops::Range<usize> {
            TABLE_WORDS + 2 * self.lane..TABLE_WORDS + 2 * (self.lane + INITIAL_FOLDING_FACTOR)
        }

        /// Everything after the tables: `f^(1)`, `mu` when present, the OOD answer.
        fn after_tables(&self) -> std::ops::Range<usize> {
            TABLE_WORDS..self.group[0].len()
        }
    }

    /// `doc/zk-mode.md` 3.7, "The lane fold": as built (the group at lanes `n - 4 .. n`, the group claim), level 0
    /// reveals `K`-linear functionals of the data that no group word masks. The lane-fold tables reveal `6, 12, 24` `K`
    /// words of the data at `n = 8, 16, 64`, and `f^(1)`'s high part `2, 4, 8`: the top `popcount(n/4 - 1)`
    /// coefficients of `f^(1)` reach only data lanes. The counts do not depend on `kappa` or the challenges.
    #[test]
    fn the_built_level_zero_reveals_data() {
        let mut rng = StdRng::seed_from_u64(0x6A0C);
        for kappa in [5usize, 6] {
            for (n, tables, high, total) in [(8usize, 6usize, 2usize, 14usize), (16, 12, 4, 24), (64, 24, 8, 44)] {
                let group: Vec<usize> = (n - 4..n).collect();
                let model = LevelZero::new(kappa, n, &group, true, &mut rng);
                let leak = |(g, b): (usize, usize)| b - g;
                assert_eq!(
                    leak(model.ranks(model.tables())),
                    tables,
                    "kappa {kappa}, n {n}: tables"
                );
                assert_eq!(
                    leak(model.ranks(model.f1_high())),
                    high,
                    "kappa {kappa}, n {n}: f^(1)'s high part"
                );
                assert_eq!(
                    leak(model.ranks(0..model.group[0].len())),
                    total,
                    "kappa {kappa}, n {n}: in all"
                );
            }
        }
    }

    /// The group claim does not mask the lane-fold tables whatever the group's place: with the group at lane 0 the
    /// tables still reveal data.
    #[test]
    fn no_group_placement_masks_the_lane_fold_tables() {
        let mut rng = StdRng::seed_from_u64(0x6A0D);
        for n in [8usize, 16, 64] {
            let model = LevelZero::new(6, n, &[0, 1, 2, 3], true, &mut rng);
            let (g, b) = model.ranks(model.tables());
            assert!(g < b, "n {n}: the group masks the tables ({g} of {b})");
        }
    }

    /// The fix `doc/zk-mode.md` 3.7 proposes: the lane-fold tables under pads, and a random group of four lanes with
    /// lane 0 and a lane of one bit among them, such that every fold bit below `log2 n` is one in some group lane.
    /// Then the group's words mask `f^(1)` (low and high) and the OOD answer jointly, with no group claim: the ranks
    /// with and without the data agree. An aligned group (lanes `0..4`) does not, its weights sharing the factor of
    /// rounds 3 to 6; nor does `{0, 3, 12, 48}`, whose only lane of weight degree 5 or more is lane 0.
    #[test]
    fn a_group_covering_every_fold_bit_masks_f1_and_the_ood_answer() {
        let mut rng = StdRng::seed_from_u64(0x6A0E);
        for kappa in [5usize, 6, 8] {
            for (n, group) in [
                (8usize, [0usize, 1, 2, 4]),
                (16, [0, 3, 4, 8]),
                (36, [0, 7, 24, 32]),
                (64, [0, 1, 6, 56]),
            ] {
                let model = LevelZero::new(kappa, n, &group, false, &mut rng);
                let (g, b) = model.ranks(model.after_tables());
                assert_eq!(g, b, "kappa {kappa}, n {n}, group {group:?}");
            }
        }
        for (n, group) in [(16usize, [0usize, 1, 2, 3]), (64, [0, 1, 2, 3]), (64, [0, 3, 12, 48])] {
            let model = LevelZero::new(6, n, &group, false, &mut rng);
            let (g, b) = model.ranks(model.after_tables());
            assert!(g < b, "n {n}: the group {group:?} masks f^(1)");
        }
    }
}
