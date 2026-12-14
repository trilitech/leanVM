// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! WHIR (Annex B, protocol `fig:protocol`): the commitment to a stack of `K` words, and the opening of one weighted
//! claim on it.
//!
//! Level 0 commits `K` words; every challenge, round message, weight and folded polynomial is `E`, and a deeper level
//! commits its `E` lanes as three `K` words each. The encoding domains and their twiddles lie in `K`.
//!
//! The opening runs Annex B's levels. Level `i`
//!
//! 1. folds its lanes `ell_i` times (`FoldRounds`), each fold a degree-2 sumcheck round on the weight times the
//!    polynomial: level 0 on the weight's terms (`whir_lanes`), the deeper levels in the clear (`Dense`);
//! 2. below the last level, commits the folded polynomial as the next level's message, sends its value at an OOD point,
//!    draws the queries and `lambda`, opens its own oracle at the queries, and adds the OOD and query claims' weights
//!    to the weight, the queries' by `induce_basis`;
//! 3. at the last level, sends the folded polynomial, opens its oracle at the queries, and closes with the tail
//!    sumcheck.

use fiat_shamir::merkle::Hash;
use primitives::field::{Acc8, F64, F192, F192x8, dot, powers};
use primitives::hash::OUT_LEN;
use primitives::multilinear::{eq_table, product_sumcheck};
use primitives::transcript::ProverState;

use crate::merkle::{LeafHasher, MerkleTree};
use crate::ntt::AdditiveNttF64;
use crate::whir_induce::induce_basis;
use crate::whir_lanes::LaneRounds;
use verifier::{INITIAL_FOLDING_FACTOR, MIN_LOG_INV_RATE, QUERY_GRINDING_BITS, WhirConfig};

/// Elements a task of a parallel pass takes.
const CHUNK: usize = 1 << 12;

/// The pairs `(v[2q], v[2q + 1])` for the eight `q` from `q`, as their first and their second elements, zero past `v`.
fn pairs8(v: &[F192], q: usize) -> (F192x8, F192x8) {
    let at = |i: usize| v.get(i).copied().unwrap_or(F192::ZERO);
    let first = core::array::from_fn(|j| at(2 * (q + j)));
    let second = core::array::from_fn(|j| at(2 * (q + j) + 1));
    (F192x8::from_array(&first), F192x8::from_array(&second))
}

/// `interp(x[2q], x[2q + 1], r)` for every pair: the pooled SIMD form of [`fold`](primitives::multilinear::fold)
/// `(x, 1, r)`, for the large weight table.
fn fold_pairs(x: &[F192], r: F192) -> Vec<F192> {
    let r = F192x8::splat(r);
    crate::collect_chunks(x.len() / 2, |k| {
        let (lo, hi) = pairs8(x, 8 * k);
        (lo + r * (lo + hi)).to_array()
    })
}

/// [`dot`] with the pool.
fn dot_par(a: &[F192], b: &[F192]) -> F192 {
    assert_eq!(a.len(), b.len());
    let chunk = |t: usize| t * CHUNK..((t + 1) * CHUNK).min(a.len());
    parallel::map_reduce(
        a.len().div_ceil(CHUNK),
        || F192::ZERO,
        |t| dot(&a[chunk(t)], &b[chunk(t)]),
        |a, v| a + v,
    )
}

/// A committed oracle: its codeword, kept whole, a row per domain point, and the Merkle tree over the rows.
pub(crate) struct ProverData {
    codeword: Vec<F64>,
    /// The row's width. A level-0 leaf is `2^ell_0` `K` words, the last lane first: the committed lanes' row behind
    /// the others' zeros. A deeper level's row is its leaf: `E` lanes, lane 0 first, three words each.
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
/// `M(x) R_u(x)`, `M(x) = What_kappa(x + s)` the padding multiplier ([`verifier::zk_padding_factor`]), `R_u` the
/// novel-basis polynomial of the `npad` words `pads[u npad..]`, `kappa` the lane's variables and `s` the first basis
/// element past the domain. Row `x`'s leaf is salted (`doc/zk-mode.md`, "Commit"): the row is `salts[SALT_WORDS x..]`
/// then the lanes.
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
        message.len() == n_lanes << log_rows && n_lanes == 1 << INITIAL_FOLDING_FACTOR,
        "a zk stack commits every lane"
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
    // The multiplier `M(x) = What_kappa(x + s)`: `What_kappa` is F_2-linear, its value at a point the sum of its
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
    let hasher = LeafHasher::new(row_words, row_words);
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
fn commit_ext(message: &[F192], log_msg_cols: usize, log_lanes: usize, log_inv_rate: usize) -> ProverData {
    assert_eq!(message.len(), 1 << (log_msg_cols + log_lanes));
    let (log_domain, row_words) = (log_msg_cols + log_inv_rate, 3 << log_lanes);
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

/// A level's fold rounds: round `j` binds lane variable `j`, pairing the lanes `2m` and `2m + 1`, which become
/// `(1 + alpha) v_2m + alpha v_(2m+1)`, and so does the weight.
pub(crate) trait FoldRounds {
    /// The round polynomial of the weight times the lanes, summed over the pairs: its value at zero and its coefficient
    /// of `X^2`.
    fn message(&mut self) -> [F192; 2];
    fn fold(&mut self, alpha: F192);
}

/// Level 0's lanes and weight: once its rounds are done, the folded polynomial and the weight.
pub(crate) trait Level0: FoldRounds {
    fn finish(self) -> (Vec<F192>, Vec<F192>);
}

impl Level0 for LaneRounds {
    fn finish(self) -> (Vec<F192>, Vec<F192>) {
        LaneRounds::finish(self)
    }
}

impl Level0 for Dense {
    fn finish(self) -> (Vec<F192>, Vec<F192>) {
        (self.f, self.w)
    }
}

/// Level `level`'s `k` fold rounds: each round's polynomial, then its challenge. Returns the challenges.
fn fold_rounds(ps: &mut ProverState, lanes: &mut impl FoldRounds, level: usize, k: usize) -> Vec<F192> {
    let mut challenges = Vec::with_capacity(k);
    for round in 0..k {
        let _span = tracing::info_span!("Fold round", level, round).entered();
        let [zero, infinity] = lanes.message();
        ps.add_round_poly(&[zero, F192::ZERO, infinity], false);
        let alpha = ps.sample();
        lanes.fold(alpha);
        challenges.push(alpha);
    }
    challenges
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
        f = fold_pairs(&f, alpha);
    }
    f
}

/// A deeper level's polynomial and weight in the clear, a round's lanes their low index bits: a round's pair `q` is
/// `(f[2q], f[2q + 1])` under the weights `(w[2q], w[2q + 1])`.
pub(crate) struct Dense {
    pub(crate) f: Vec<F192>,
    pub(crate) w: Vec<F192>,
}

impl FoldRounds for Dense {
    fn message(&mut self) -> [F192; 2] {
        let pairs = self.f.len() / 2;
        parallel::map_reduce(
            pairs.div_ceil(CHUNK),
            || [F192::ZERO; 2],
            |t| {
                let mut acc = [Acc8::ZERO; 2];
                for q in (t * CHUNK..((t + 1) * CHUNK).min(pairs)).step_by(8) {
                    let ((f0, f1), (w0, w1)) = (pairs8(&self.f, q), pairs8(&self.w, q));
                    acc[0] += w0.mul_unreduced(f0);
                    acc[1] += (w0 + w1).mul_unreduced(f0 + f1);
                }
                acc.map(Acc8::sum)
            },
            |a, b| [a[0] + b[0], a[1] + b[1]],
        )
    }

    fn fold(&mut self, alpha: F192) {
        (self.f, self.w) = (fold_pairs(&self.f, alpha), fold_pairs(&self.w, alpha));
    }
}

/// `count` query positions in `0..block_len` in transcript order, duplicates kept: each challenge `c_0 + c_1 y +
/// c_2 y^2`, as the integer `c_0 + 2^64 c_1 + 2^128 c_2`, gives `floor(192 / log_2(block_len))` of them, its runs of
/// `log_2(block_len)` bits from the low end, as `verifier`'s `whir.rs` reads them.
fn sample_queries(ps: &mut ProverState, block_len: usize, count: usize) -> Vec<usize> {
    let d = block_len.trailing_zeros() as usize;
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let limbs = ps.sample().to_limbs();
        for j in 0..(192 / d).min(count - out.len()) {
            let (limb, shift) = (j * d / 64, j * d % 64);
            let high = limbs.get(limb + 1).map_or(0, |&l| u128::from(l) << 64);
            let window = (u128::from(limbs[limb]) | high) >> shift;
            out.push(window as usize & (block_len - 1));
        }
    }
    out
}

/// A zk-mode opening's hiding check on level 0's challenges (`crate::zk_checks`).
pub(crate) type HidingCheck<'a> = dyn Fn(&[F192]) -> bool + 'a;

/// Prove the weighted claim `<W, f>` on the stack `f` committed in `committed`, `level0` holding its lanes and the
/// weight `W` (as terms, or written out). The caller has bound the commitment and every claim the weight batches.
///
/// A zk-mode opening (`committed` padded) sends `padfold` after level 0's rounds, every message in the clear
/// (`doc/zk-mode.md`, "The stack's opening in zk mode"). `check`, its hiding check (`crate::zk_checks`), runs on level
/// 0's challenges once its rounds are done; if it fails the transcript is marked rejected and the caller proves again.
pub(crate) fn open(
    ps: &mut ProverState,
    config: &WhirConfig,
    mut level0: impl Level0,
    committed: ProverData,
    check: Option<&HidingCheck<'_>>,
) {
    let levels = config.folds.len();
    let lane_challenges = fold_rounds(ps, &mut level0, 0, config.folds[0]);
    if let Some(check) = check
        && !check(&lane_challenges)
    {
        crate::zk_checks::note_rejection();
        ps.reject();
    }
    // `p`: the folded polynomial; `w`: the weight.
    let (mut p, mut w) = level0.finish();
    if !committed.pads.is_empty() {
        let padfold = tracing::info_span!("Padding fold")
            .in_scope(|| fold_pads(&committed.pads, config.padding, &lane_challenges));
        #[cfg(test)]
        let padfold = forge::apply(&mut p, &w, padfold, &lane_challenges, config.log_inv_rates[0]);
        ps.add_scalars(&padfold);
    }
    let mut oracle = committed;
    for level in 0..levels {
        if level > 0 {
            let mut dense = Dense { f: p, w };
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
            tracing::info_span!("Tail").in_scope(|| product_sumcheck(ps, p, w, 1, F192::ONE));
            return;
        }

        // (commit) The folded polynomial is the next level's message.
        let k = config.folds[level + 1];
        let next = tracing::info_span!("Commit", level = level + 1)
            .in_scope(|| commit_ext(&p, mu - k, k, config.log_inv_rates[level + 1]));
        ps.add_root(&next.root());

        // (ood) The message's value at a point the next level's list is bound by.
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
    /// plus `epsilon prod_j fc_j`; the forger moves `<w, p>` by as much.
    pub(super) fn apply(p: &mut [F192], w: &[F192], mut padfold: Vec<F192>, rounds: &[F192], rate: usize) -> Vec<F192> {
        let Some(forge) = FORGE.with(|f| f.borrow_mut().take()) else {
            return padfold;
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
        padfold
    }
}

#[cfg(test)]
#[path = "whir_hiding.rs"]
mod hiding_tests;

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

    /// A dense round sends the two inner products over the pairs, written out, and its fold interpolates both tables
    /// at `alpha` pair by pair.
    #[test]
    fn dense_round_matches_the_direct_inner_products() {
        let mut rng = StdRng::seed_from_u64(0xF01D);
        for n in [1usize, 3, 4, 12, 16] {
            let mut dense = Dense {
                f: (0..2 << n).map(|_| rng.random()).collect(),
                w: (0..2 << n).map(|_| rng.random()).collect(),
            };
            let alpha: F192 = rng.random();
            let pairs = |v: &[F192]| v.as_chunks::<2>().0.to_vec();
            let (f, w) = (pairs(&dense.f), pairs(&dense.w));
            let zero = f.iter().zip(&w).map(|([f0, _], [w0, _])| *f0 * *w0).sum();
            let infinity = f
                .iter()
                .zip(&w)
                .map(|([f0, f1], [w0, w1])| (*f0 + *f1) * (*w0 + *w1))
                .sum();
            assert_eq!(dense.message(), [zero, infinity], "n {n}");
            dense.fold(alpha);
            assert_eq!(dense.f, fold(&f.concat(), 1, alpha), "lanes, n {n}");
            assert_eq!(dense.w, fold(&w.concat(), 1, alpha), "weight, n {n}");
        }
    }

    /// After a level's folds, the folded polynomial at a domain point is the codeword's row there folded by the level's
    /// challenges.
    #[test]
    fn folded_lane_matches_the_folded_codeword_rows() {
        let mut rng = StdRng::seed_from_u64(0xC0DE);
        for (k, mu, log_inv_rate) in [(1usize, 4usize, 1usize), (2, 6, 2), (4, 8, 1), (4, 10, 3)] {
            let f: Vec<F192> = (0..1 << (mu + k)).map(|_| rng.random()).collect();
            let oracle = commit_ext(&f, mu, k, log_inv_rate);
            let mut dense = Dense {
                f,
                w: (0..1 << (mu + k)).map(|_| rng.random()).collect(),
            };
            let alphas: Vec<F192> = (0..k).map(|_| rng.random()).collect();
            for &alpha in &alphas {
                dense.fold(alpha);
            }
            let p = dense.f;
            assert_eq!(p.len(), 1 << mu);
            for q in (0..20).map(|_| rng.random_range(0..oracle.block_len())) {
                // The row's lanes, lane 0 first, three words each, folded pairwise round by round.
                let lanes = oracle.row(q).as_chunks::<3>().0.iter();
                let mut vals: Vec<F192> = lanes.map(|&[c0, c1, c2]| F192::new(c0.0, c1.0, c2.0)).collect();
                for &alpha in &alphas {
                    vals = fold(&vals, 1, alpha);
                }
                let want = novel_sum_at(&p, &novel_basis_at(&Subspace::new(mu), q));
                assert_eq!(vals, [want], "k {k}, mu {mu}, position {q}");
            }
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
        let claims: Vec<StackClaim> = blocks
            .iter()
            .map(|&(offset, vars)| StackClaim {
                offset: stack.physical(offset as u64) as usize,
                low_point: (0..vars).map(|_| rng.random()).collect(),
            })
            .collect();
        let values = blocks
            .iter()
            .zip(&claims)
            .map(|(&(offset, vars), claim)| {
                to_e(primitives::multilinear::mle_eval_par(
                    &data[offset..][..1 << vars],
                    &claim.low_point,
                ))
            })
            .collect();
        let points = claims
            .iter()
            .map(|claim| (claim.offset as u64, claim.low_point.iter().map(|&v| to_e(v)).collect()))
            .collect();
        (claims, values, points)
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
            let ring = RingSwitchOpen {
                offset: 0,
                points: Vec::new(),
            };
            let map = crate::stack_open::RingMap([F192::ZERO; crate::ring_switch::DEGREE_E]);
            crate::stack_open::open_zk(&mut ps, committed, &claims, &ring, map, |_| Vec::new());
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
            let ring = RingSwitchOpen {
                offset: 0,
                points: Vec::new(),
            };
            let map = crate::stack_open::RingMap([F192::ZERO; crate::ring_switch::DEGREE_E]);
            // No key claims: the weight on the keys is zero, and the two key claims' powers go unused.
            crate::stack_open::open_zk(&mut ps, committed, &claims, &ring, map, |_| Vec::new());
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
    pub(super) fn pad_factor(subspace: &Subspace, kappa: usize, log_domain: usize, x: usize) -> F64 {
        F64(subspace.at(verifier::K(x as u64 | 1 << log_domain))[kappa].0)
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
    /// row is behind its salt.
    #[test]
    fn padded_codeword_adds_the_shifted_padding() {
        let mut rng = StdRng::seed_from_u64(0x9AD);
        let n_lanes = 1usize << INITIAL_FOLDING_FACTOR;
        for (log_n, log_inv_rate, npad) in [(16usize, 1usize, 60usize), (17, 2, 113), (16, 3, 5)] {
            let kappa = log_n - INITIAL_FOLDING_FACTOR;
            let message: Vec<F64> = (0..n_lanes << kappa).map(|_| rng.random()).collect();
            let pads: Vec<F64> = (0..n_lanes * npad).map(|_| rng.random()).collect();
            let plain = super::commit(&message, log_n, log_inv_rate);
            let log_domain = kappa + log_inv_rate;
            let salt = verifier::zk::SALT_WORDS;
            let salts: Vec<F64> = (0..salt << log_domain).map(|_| rng.random()).collect();
            let padded = commit_padded(&message, log_n, log_inv_rate, pads.clone(), &salts);
            let subspace = Subspace::new(kappa);
            for q in (0..12).map(|_| rng.random_range(0..1usize << log_domain)) {
                let what = novel_basis_at(&subspace, q);
                let factor = pad_factor(&subspace, kappa, log_domain, q);
                for t in 0..n_lanes {
                    // Lane t of a row is message block n_lanes - 1 - t.
                    let pad = &pads[(n_lanes - 1 - t) * npad..][..npad];
                    let pad: Vec<F192> = pad.iter().map(|&w| F192::from(w)).collect();
                    let want = F192::from(plain.row(q)[t]) + novel_sum_at(&pad, &what).mul_base(factor);
                    assert_eq!(
                        F192::from(padded.row(q)[salt + t]),
                        want,
                        "log_n {log_n}, row {q}, lane {t}"
                    );
                }
                assert_eq!(padded.row(q)[..salt], salts[salt * q..][..salt]);
            }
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
}
