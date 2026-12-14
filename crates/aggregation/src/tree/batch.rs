//! The host side of `guests/tree_batch.py`: claims on one stacked bytecode batched into one, by the transcript the
//! guest mirrors and a sumcheck over the bytecode. It follows upstream's `deferred` (the low variables first, on
//! per-claim sums, no grind), generic in the bytecode and in the claim list rather than tied to the aggregation guest's
//! own.

use crate::MAX_RECURSIONS;
use crate::cells::count;
use crate::error::AggregateError;
use crate::hints::SubHints;
use fiat_shamir_prover::{FiatShamirState, RATE_SCALARS};
use isa::Prover;
use lean_vm_core::cpu::{from_scalar, to_scalar};
use primitives::field::F192;
// `eq` tables on the calling thread: the batch runs under either prover.
use primitives::multilinear::{eq_table_serial as eq_table, interp};
use std::ops::Range;

/// The batch transcript's label (`TREE_LABEL_0`, `TREE_LABEL_1` in the guest).
pub(crate) const TREE_BATCH_LABEL: &[u8] = b"leanvm/foreign-tree-batch/v1";

/// The most claims one batch takes: a node's fresh claims and its children's carried ones. At `|E| = 2^192` the
/// batching challenge's error, `MAX_CLAIMS / |E|`, needs no grind, as upstream's batch takes none.
pub(crate) const MAX_CLAIMS: usize = 2 * MAX_RECURSIONS;

/// Low variables of the stacked bytecode, which the batch binds first, at most.
const BLOCK_VARS: usize = 10;

/// A claim on a stacked bytecode: its multilinear extension takes `value` at `point`, lowest variable first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub point: Vec<F192>,
    pub value: F192,
}

impl Claim {
    /// The cells a statement and the batch transcript take: the point, then the value.
    pub fn words(&self) -> impl Iterator<Item = F192> + '_ {
        self.point.iter().copied().chain([self.value])
    }

    /// The claim at the all-zeros point of `vars` coordinates on `table`, where the value is its first entry.
    pub(crate) fn zero(table: &[u64]) -> Self {
        Self {
            point: vec![F192::ZERO; table.len().trailing_zeros() as usize],
            value: F192::new(table[0], 0, 0),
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
    pub(crate) fn sums<P: Prover>(&self, point: &[F192]) -> Vec<F192> {
        let width = 1 << self.low;
        // The all-zeros point weighs the first row alone.
        if point.iter().all(|&x| x == F192::ZERO) {
            return self.words[..width].iter().map(|&w| F192::new(w, 0, 0)).collect();
        }
        let eq = &eq_table(&point[self.low..])[self.live.clone()];
        if self.by_prover() {
            let eq: Vec<_> = eq.iter().map(to_scalar).collect();
            return P::combine_rows(self.live_words(), &eq)
                .into_iter()
                .map(from_scalar)
                .collect();
        }
        let mut sums = vec![F192::ZERO; width];
        for (row, &weight) in self.live_words().chunks(width).zip(eq) {
            for (sum, &w) in sums.iter_mut().zip(row) {
                *sum += weight * F192::new(w, 0, 0);
            }
        }
        sums
    }

    /// The bytecode at `point`, from its [`Self::sums`].
    pub(crate) fn value(&self, sums: &[F192], point: &[F192]) -> F192 {
        eq_table(&point[..self.low])
            .iter()
            .zip(sums)
            .map(|(&eq, &sum)| eq * sum)
            .sum()
    }

    /// Each row's dot product with `weights` over its entries, zero for the rows outside the live ones.
    fn dots<P: Prover>(&self, weights: &[F192]) -> Vec<F192> {
        let mut out = vec![F192::ZERO; self.words.len() >> self.low];
        let dots: Vec<F192> = if self.by_prover() {
            let weights: Vec<_> = weights.iter().map(to_scalar).collect();
            P::dot_rows(self.live_words(), &weights)
                .into_iter()
                .map(from_scalar)
                .collect()
        } else {
            let rows = self.live_words().chunks(weights.len());
            rows.map(|row| row.iter().zip(weights).map(|(&w, &e)| e * F192::new(w, 0, 0)).sum())
                .collect()
        };
        out[self.live.clone()].copy_from_slice(&dots);
        out
    }
}

fn fold_lsb(table: &mut Vec<F192>, challenge: F192) {
    let half = table.len() / 2;
    for i in 0..half {
        table[i] = interp(table[2 * i], table[2 * i + 1], challenge);
    }
    table.truncate(half);
}

/// Compressed product-sumcheck round message of `u·m`: (g1, g∞), g0 recovered from the running claim.
fn round_msg(u: &[F192], m: &[F192]) -> (F192, F192) {
    (0..u.len() / 2).fold((F192::ZERO, F192::ZERO), |acc, i| {
        let (u0, u1) = (u[2 * i], u[2 * i + 1]);
        let (m0, m1) = (m[2 * i], m[2 * i + 1]);
        (acc.0 + u1 * m1, acc.1 + (u0 + u1) * (m0 + m1))
    })
}

/// One round, in the order the guest's `batch_sumcheck` reads it: observe `(g1, g∞)`, squeeze the challenge, record
/// the words, and fold the running claim. Returns the challenge.
fn absorb_round(
    transcript: &mut FiatShamirState<F192>,
    messages: &mut Vec<F192>,
    challenges: &mut Vec<F192>,
    claim: &mut F192,
    (g1, gi): (F192, F192),
) -> F192 {
    transcript.observe(g1);
    transcript.observe(gi);
    let challenge = transcript.sample();
    messages.extend([g1, gi]);
    challenges.push(challenge);
    let g0 = *claim + g1;
    let c1 = g0 + g1 + gi;
    *claim = (gi * challenge + c1) * challenge + g0;
    challenge
}

/// Batch `claims`, each with its [`Table::sums`], all on `table`, into one claim on it, as the guest's `tree_batch`
/// does: returns its hints (`tree_bc_msgs`, `tree_bc_star`) and the claim. Fails if a claim's value is not the
/// bytecode's at its point: a carried claim is a child's, which the host does not trust.
pub(crate) fn batch<P: Prover>(
    table: &Table,
    claims: &[(Claim, Vec<F192>)],
) -> Result<(SubHints, Claim), AggregateError> {
    let (vars, low) = (table.vars, table.low);
    assert!((1..=MAX_CLAIMS).contains(&claims.len()));
    assert!(claims.iter().all(|(claim, _)| claim.point.len() == vars));
    let _span = tracing::info_span!("Tree batch", vars, claims = claims.len()).entered();

    // The count, then each claim, each padded with zeros to whole rates.
    let mut transcript = FiatShamirState::from_label(TREE_BATCH_LABEL);
    let pad = |transcript: &mut FiatShamirState<F192>, n: usize| {
        for _ in 0..n.next_multiple_of(RATE_SCALARS) - n {
            transcript.observe(F192::ZERO);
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
    let lam = transcript.sample();
    let powers: Vec<F192> = std::iter::successors(Some(F192::ONE), |&power| Some(power * lam))
        .take(claims.len())
        .collect();
    let mut running: F192 = powers.iter().zip(claims).map(|(&g, (c, _))| g * c.value).sum();
    let mut messages: Vec<F192> = Vec::new();
    let mut challenges = Vec::new();

    // The low rounds, on each claim's sums against its `eq` on the low variables, scaled by its power of `lam`.
    let mut sums: Vec<Vec<F192>> = claims.iter().map(|(_, sums)| sums.clone()).collect();
    let mut low_weights: Vec<Vec<F192>> = claims
        .iter()
        .zip(&powers)
        .map(|((c, _), &power)| eq_table(&c.point[..low]).into_iter().map(|eq| power * eq).collect())
        .collect();
    for _ in 0..low {
        let msg = sums
            .iter()
            .zip(&low_weights)
            .fold((F192::ZERO, F192::ZERO), |acc, (s, w)| {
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
    let mut weights = vec![F192::ZERO; rows.len()];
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
    if running != value * weights[0] {
        return Err(AggregateError::InvalidChild);
    }
    let hints = vec![("tree_bc_msgs", messages), ("tree_bc_star", vec![value])];
    Ok((
        hints,
        Claim {
            point: challenges,
            value,
        },
    ))
}
