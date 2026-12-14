//! The host side of `guests/tree_batch.py`: claims on one stacked bytecode batched into one, by the transcript the
//! guest mirrors and a sumcheck over the bytecode. It follows upstream's `deferred` (the low variables first, on
//! per-claim sums), generic in the bytecode and in the claim list rather than tied to the aggregation guest's own.

use crate::MAX_RECURSIONS;
use crate::cells::count;
use crate::deferred::BATCH_LAM_GRIND_BITS;
use crate::hints::SubHints;
use fiat_shamir_prover::{FiatShamirState, RATE_SCALARS, Sequential, grinding_bits};
use isa::Prover;
use lean_vm_core::cpu::{from_scalar, to_scalar};
use primitives::field::F128;
// `eq` tables on the calling thread: the batch runs under either prover.
use primitives::multilinear::{eq_table_serial as eq_table, interp};
use std::ops::Range;

/// The batch transcript's label (`TREE_LABEL_0`, `TREE_LABEL_1` in the guest).
pub(crate) const TREE_BATCH_LABEL: &[u8] = b"leanvm/foreign-tree-batch/v1";

/// The most claims one batch takes: a node's fresh claims and its children's carried ones. The challenge's grind,
/// upstream's `BATCH_LAM_GRIND_BITS`, is sized for as many.
pub(crate) const MAX_CLAIMS: usize = 2 * MAX_RECURSIONS;

/// Low variables of the stacked bytecode, which the batch binds first, at most.
const BLOCK_VARS: usize = 10;

/// A claim on a stacked bytecode: its multilinear extension takes `value` at `point`, lowest variable first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub point: Vec<F128>,
    pub value: F128,
}

impl Claim {
    /// The cells a statement and the batch transcript take: the point, then the value.
    pub fn words(&self) -> impl Iterator<Item = F128> + '_ {
        self.point.iter().copied().chain([self.value])
    }

    /// The claim at the all-zeros point of `vars` coordinates on `table`, where the value is its first entry.
    pub(crate) fn zero(table: &[u64]) -> Self {
        Self {
            point: vec![F128::ZERO; table.len().trailing_zeros() as usize],
            value: F128::new(table[0], 0),
        }
    }
}

/// A stacked bytecode in rows of `2^low` entries, and the rows that hold a nonzero entry, rounded out to groups of 8
/// (as `Prover::combine_rows` may require): every other row is zero.
pub(crate) struct Table<'a> {
    words: &'a [u64],
    vars: usize,
    low: usize,
    live: Range<usize>,
}

impl<'a> Table<'a> {
    pub(crate) fn new(words: &'a [u64]) -> Self {
        assert!(words.len().is_power_of_two());
        let vars = words.len().trailing_zeros() as usize;
        let low = vars.min(BLOCK_VARS);
        let rows = words.len() >> low;
        let live_row = |r: &usize| words[r << low..(r + 1) << low].iter().any(|&w| w != 0);
        let live = match ((0..rows).find(live_row), (0..rows).rfind(live_row)) {
            (Some(start), Some(end)) if rows.is_multiple_of(8) => {
                start / 8 * 8..(end + 1).next_multiple_of(8).min(rows)
            }
            (Some(_), Some(_)) => 0..rows,
            _ => 0..0,
        };
        Self { words, vars, low, live }
    }

    fn live_words(&self) -> &[u64] {
        &self.words[self.live.start << self.low..self.live.end << self.low]
    }

    /// Whether the prover's row passes apply: whole groups of 8 rows of a width of whole groups of 8.
    fn by_prover(&self) -> bool {
        self.live.len().is_multiple_of(8) && self.low >= 3
    }

    /// `Σ_r eq(point[low..], r) · row_r`: the bytecode with the point's weight on its high variables summed out, so a
    /// point's value is read off it ([`Self::value`]) and the batch's low rounds run on it.
    pub(crate) fn sums<P: Prover>(&self, point: &[F128]) -> Vec<F128> {
        let width = 1 << self.low;
        // The all-zeros point weighs the first row alone.
        if point.iter().all(|&x| x == F128::ZERO) {
            return self.words[..width].iter().map(|&w| F128::new(w, 0)).collect();
        }
        let eq = &eq_table(&point[self.low..])[self.live.clone()];
        if self.by_prover() {
            let eq: Vec<_> = eq.iter().map(to_scalar).collect();
            return P::combine_rows(self.live_words(), &eq)
                .into_iter()
                .map(from_scalar)
                .collect();
        }
        let mut sums = vec![F128::ZERO; width];
        for (row, &weight) in self.live_words().chunks(width).zip(eq) {
            for (sum, &w) in sums.iter_mut().zip(row) {
                *sum += weight * F128::new(w, 0);
            }
        }
        sums
    }

    /// The bytecode at `point`, from its [`Self::sums`].
    pub(crate) fn value(&self, sums: &[F128], point: &[F128]) -> F128 {
        eq_table(&point[..self.low])
            .iter()
            .zip(sums)
            .map(|(&eq, &sum)| eq * sum)
            .sum()
    }

    /// Each row's dot product with `weights` over its entries, zero for the rows outside the live ones.
    fn dots<P: Prover>(&self, weights: &[F128]) -> Vec<F128> {
        let mut out = vec![F128::ZERO; self.words.len() >> self.low];
        let dots: Vec<F128> = if self.by_prover() {
            let weights: Vec<_> = weights.iter().map(to_scalar).collect();
            P::dot_rows(self.live_words(), &weights)
                .into_iter()
                .map(from_scalar)
                .collect()
        } else {
            let rows = self.live_words().chunks(weights.len());
            rows.map(|row| row.iter().zip(weights).map(|(&w, &e)| e * F128::new(w, 0)).sum())
                .collect()
        };
        out[self.live.clone()].copy_from_slice(&dots);
        out
    }
}

fn fold_lsb(table: &mut Vec<F128>, challenge: F128) {
    let half = table.len() / 2;
    for i in 0..half {
        table[i] = interp(table[2 * i], table[2 * i + 1], challenge);
    }
    table.truncate(half);
}

/// Compressed product-sumcheck round message of `u·m`: (g1, g∞), g0 recovered from the running claim.
fn round_msg(u: &[F128], m: &[F128]) -> (F128, F128) {
    (0..u.len() / 2).fold((F128::ZERO, F128::ZERO), |acc, i| {
        let (u0, u1) = (u[2 * i], u[2 * i + 1]);
        let (m0, m1) = (m[2 * i], m[2 * i + 1]);
        (acc.0 + u1 * m1, acc.1 + (u0 + u1) * (m0 + m1))
    })
}

/// One round, in the order the guest's `batch_sumcheck` reads it: observe `(g1, g∞)`, grind for degree two, squeeze
/// the challenge, record the words and the nonce, and fold the running claim. Returns the challenge.
fn absorb_round(
    transcript: &mut FiatShamirState<F128>,
    messages: &mut Vec<F128>,
    challenges: &mut Vec<F128>,
    claim: &mut F128,
    (g1, gi): (F128, F128),
) -> F128 {
    transcript.observe(g1);
    transcript.observe(gi);
    let nonce = transcript.grind::<Sequential>(grinding_bits(2));
    let challenge = transcript.sample();
    messages.extend([g1, gi]);
    messages.extend(nonce.map(|nonce| F128::new(nonce, 0)));
    challenges.push(challenge);
    let g0 = *claim + g1;
    let c1 = g0 + g1 + gi;
    *claim = (gi * challenge + c1) * challenge + g0;
    challenge
}

/// Batch `claims`, each with its [`Table::sums`], all on `table`, into one claim on it, as the guest's `tree_batch`
/// does: returns its hints (`tree_bc_msgs`, `tree_bc_star`) and the claim.
pub(crate) fn batch<P: Prover>(table: &Table, claims: &[(Claim, Vec<F128>)]) -> (SubHints, Claim) {
    let (vars, low) = (table.vars, table.low);
    assert!((1..=MAX_CLAIMS).contains(&claims.len()));
    assert!(claims.iter().all(|(claim, _)| claim.point.len() == vars));
    let _span = tracing::info_span!("Tree batch", vars, claims = claims.len()).entered();

    // The count, then each claim, each padded with zeros to whole rates.
    let mut transcript = FiatShamirState::from_label(TREE_BATCH_LABEL);
    let pad = |transcript: &mut FiatShamirState<F128>, n: usize| {
        for _ in 0..n.next_multiple_of(RATE_SCALARS) - n {
            transcript.observe(F128::ZERO);
        }
    };
    transcript.observe(count(claims.len()));
    pad(&mut transcript, 1);
    for (claim, _) in claims {
        for word in claim.words() {
            transcript.observe(word);
        }
        pad(&mut transcript, vars + 1);
    }
    let nonce = transcript.grind::<Sequential>(BATCH_LAM_GRIND_BITS);
    let lam = transcript.sample();
    let powers: Vec<F128> = std::iter::successors(Some(F128::ONE), |&power| Some(power * lam))
        .take(claims.len())
        .collect();
    let mut running: F128 = powers.iter().zip(claims).map(|(&g, (c, _))| g * c.value).sum();
    let mut messages: Vec<F128> = nonce.map(|nonce| F128::new(nonce, 0)).into_iter().collect();
    let mut challenges = Vec::new();

    // The low rounds, on each claim's sums against its `eq` on the low variables, scaled by its power of `lam`.
    let mut sums: Vec<Vec<F128>> = claims.iter().map(|(_, sums)| sums.clone()).collect();
    let mut low_weights: Vec<Vec<F128>> = claims
        .iter()
        .zip(&powers)
        .map(|((c, _), &power)| eq_table(&c.point[..low]).into_iter().map(|eq| power * eq).collect())
        .collect();
    for _ in 0..low {
        let msg = sums
            .iter()
            .zip(&low_weights)
            .fold((F128::ZERO, F128::ZERO), |acc, (s, w)| {
                let (g1, gi) = round_msg(s, w);
                (acc.0 + g1, acc.1 + gi)
            });
        let r = absorb_round(&mut transcript, &mut messages, &mut challenges, &mut running, msg);
        for t in sums.iter_mut().chain(&mut low_weights) {
            fold_lsb(t, r);
        }
    }
    // The rest: every row against the low challenges, and each claim's `eq` on the rows, scaled by what its low
    // variables left.
    let mut rows = table.dots::<P>(&eq_table(&challenges));
    let mut weights = vec![F128::ZERO; rows.len()];
    for ((c, _), low_weight) in claims.iter().zip(&low_weights) {
        for (weight, eq) in weights.iter_mut().zip(eq_table(&c.point[low..])) {
            *weight += low_weight[0] * eq;
        }
    }
    for _ in low..vars {
        let msg = round_msg(&rows, &weights);
        let r = absorb_round(&mut transcript, &mut messages, &mut challenges, &mut running, msg);
        fold_lsb(&mut rows, r);
        fold_lsb(&mut weights, r);
    }
    let value = rows[0];
    assert_eq!(
        running,
        value * weights[0],
        "every claim's value is the bytecode's evaluation"
    );
    let hints = vec![("tree_bc_msgs", messages), ("tree_bc_star", vec![value])];
    (
        hints,
        Claim {
            point: challenges,
            value,
        },
    )
}
