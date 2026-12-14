// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! The commitment to a stack and its opening: every claim on the committed stack in one WHIR opening (Annex B's
//! Open).
//!
//! The stack is `2^log_n` [`F64`] words, of which only the lane blocks that carry data are held, zero past them. The
//! claims are
//!
//! - **point claims** ([`StackClaim`]): multilinear evaluations of aligned slices of the stack, the weight
//!   `eq(low_point, .)` on `[offset, offset + 2^|low_point|)`, which may reach past the committed lanes;
//! - **ring-switched claims** ([`RingSwitchOpen`]): the bit slices of the slice `q_keccak` at a suffix point, each
//!   reduced by [`crate::ring_switch`] to the claim `<q_keccak, Phi(eq(point, .))>`, `q_keccak` also possibly reaching
//!   past the committed lanes.
//!
//! The prover samples the ring switch's map and then one batching challenge `lambda`, of which the ring claims take the
//! first powers and the point claims the next: the weight is `W = sum_k lambda^k W_k` (the batching step of
//! `thm:rbr`). The caller bound every claim's slices and value through the transcript already, so none is observed
//! here. `W` stays factored (`basis`), and level 0's fold rounds run on its terms (`whir_lanes`).

use std::cell::RefCell;

use primitives::field::{F64, F192, powers};
use primitives::multilinear::mle_eval_par;
use primitives::transcript::ProverState;

use crate::ring_switch::{self, RingWeight};
use crate::whir::{self, ProverData};
use crate::whir_lanes::LaneRounds;
use crate::zk_checks;
use verifier::zk::{UNIFORM_LANES, ZkRandomness, ZkStack};
use verifier::{INITIAL_FOLDING_FACTOR, MAX_STACKED_CLAIMS};

mod basis;

pub(crate) use basis::Terms;

/// A point claim on the stack: `eq(low_point, .)` on the aligned slice `[offset, offset + 2^|low_point|)`; `offset`
/// must be a multiple of `2^|low_point|`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StackClaim {
    pub offset: usize,
    pub low_point: Vec<F192>,
}

/// The ring-switched claims, all on the slice `q_keccak = stack[offset..offset + 2^qkeccak_vars]`, `offset` a multiple
/// of its length: per claim, the point of its 64 bit slices, which has `qkeccak_vars` coordinates. The caller sends
/// and checks the slices itself (the Keccak reduction checks them against its last claim), so the opening only binds
/// them to the commitment.
#[derive(Clone, Debug)]
pub struct RingSwitchOpen {
    pub offset: usize,
    pub points: Vec<Vec<F192>>,
}

impl RingSwitchOpen {
    /// `log_2` of `q_keccak`'s length in words: its claims' point length.
    pub(crate) fn qkeccak_vars(&self) -> usize {
        self.points.first().map_or(0, Vec::len)
    }
}

/// A committed stack: the codeword and its Merkle tree, and the OOD sample's claim, which [`open`] discharges last.
pub struct Committed {
    prover_data: ProverData,
    log_n: usize,
    log_inv_rate: usize,
    ood: StackClaim,
    /// The OOD answer sent, the stack's MLE at the OOD point.
    ood_value: F192,
    /// A zk-mode commitment's message and layout: the zk stack's words (the data and the keys in their lanes, the
    /// uniform lanes, zero elsewhere), which [`open_zk`] folds.
    zk: Option<(Vec<F64>, ZkStack, usize)>,
}

/// Commit to the `2^log_n`-word stack whose lane blocks that carry data are `stack` at rate `2^-log_inv_rate`, send
/// the root, and take the OOD sample that binds it: `z` of the stack's `log_n` variables, then the stack's MLE at `z`.
pub fn commit(ps: &mut ProverState, stack: &[F64], log_n: usize, log_inv_rate: usize) -> Committed {
    let prover_data = whir::commit(stack, log_n, log_inv_rate);
    ps.add_root(&prover_data.root());
    let low_point = ps.sample_vec(log_n);
    let ood_value = tracing::info_span!("OOD").in_scope(|| mle_eval_par(stack, &low_point));
    ps.add_scalar(ood_value);
    Committed {
        prover_data,
        log_n,
        log_inv_rate,
        ood: StackClaim { offset: 0, low_point },
        ood_value,
        zk: None,
    }
}

/// [`commit`] in zk mode (`doc/zk-mode.md`, "Commit" and "The zk layout"): the stack `zk` lays out, the plain
/// stack's words `stack` in the lanes its lane map gives, the key words `keys` from its key block, its uniform lanes,
/// every lane padded, every level-0 leaf salted, the randomness drawn from `rng` in the note's order: the uniform
/// lanes' words, lane by lane, then each lane's padding, lane 0 first, then each leaf's salt, leaf 0 first.
pub fn commit_zk(
    ps: &mut ProverState,
    stack: &[F64],
    keys: &[F64],
    zk: &ZkStack,
    log_inv_rate: usize,
    rng: &mut dyn ZkRandomness,
) -> Committed {
    let log_n = zk.stack_log;
    let lane = 1usize << zk.lane_vars();
    let npad = verifier::derive_zk_config(log_n, log_inv_rate)
        .unwrap_or_else(|e| panic!("zk whir config for log_n={log_n}, log_inv_rate={log_inv_rate}: {e}"))
        .padding;
    let mut message = vec![F64::ZERO; zk.lanes() * lane];
    assert!(stack.len() <= zk.lane_map.len() * lane, "the lane map covers the stack");
    for (words, &to) in stack.chunks(lane).zip(&zk.lane_map) {
        message[to * lane..][..words.len()].copy_from_slice(words);
    }
    message[zk.keys_offset..][..keys.len()].copy_from_slice(keys);
    for l in zk.random_lanes() {
        for word in &mut message[l * lane..][..lane] {
            *word = F64(rng.next_word());
        }
    }
    let pads: Vec<F64> = (0..zk.lanes() * npad).map(|_| F64(rng.next_word())).collect();
    let leaves = 1usize << (log_n - INITIAL_FOLDING_FACTOR + log_inv_rate);
    let salts: Vec<F64> = (0..leaves * verifier::zk::SALT_WORDS)
        .map(|_| F64(rng.next_word()))
        .collect();
    let prover_data = whir::commit_padded(&message, log_n, log_inv_rate, pads, &salts);
    ps.add_root(&prover_data.root());
    let low_point = ps.sample_vec(log_n);
    let ood_value = tracing::info_span!("OOD").in_scope(|| mle_eval_par(&message, &low_point));
    ps.add_scalar(ood_value);
    Committed {
        prover_data,
        log_n,
        log_inv_rate,
        ood: StackClaim { offset: 0, low_point },
        ood_value,
        zk: Some((message, zk.clone(), stack.len())),
    }
}

/// The ring switch's map, its challenges (`verifier`'s `ring_switch`). A plain opening draws it first; a zk-mode
/// proof right after the Keccak reduction, where its verifier reads the ring switch.
pub struct RingMap(pub(crate) [F192; ring_switch::DEGREE_E]);

pub fn ring_map(ps: &mut ProverState) -> RingMap {
    RingMap(ring_switch::coordinate_weights(&std::array::from_fn(|_| ps.sample())))
}

/// The zk stack's group claim (`doc/zk-mode.md`, "The group claim"): a point `p_j` of a lane's variables per uniform
/// lane, then a scalar `c_j` per uniform lane, and the value `sum_j c_j lane_(u_j)(p_j)`, sent.
pub(crate) struct GroupClaim {
    pub(crate) points: Vec<Vec<F192>>,
    pub(crate) scales: Vec<F192>,
    pub(crate) value: F192,
}

fn group_claim(ps: &mut ProverState, message: &[F64], log_n: usize) -> GroupClaim {
    let lane_vars = log_n - INITIAL_FOLDING_FACTOR;
    let points: Vec<Vec<F192>> = UNIFORM_LANES.iter().map(|_| ps.sample_vec(lane_vars)).collect();
    let scales = ps.sample_vec(UNIFORM_LANES.len());
    let value = (UNIFORM_LANES.iter().zip(&points).zip(&scales)).fold(F192::ZERO, |acc, ((&lane, point), &c)| {
        acc + c * mle_eval_par(&message[lane << lane_vars..][..1 << lane_vars], point)
    });
    ps.add_scalar(value);
    GroupClaim { points, scales, value }
}

/// Open a zk stack (`commit_zk`) in the clear (`doc/zk-mode.md`, "The stack's opening in zk mode"): the group claim,
/// then one batching challenge whose powers take, in order, the ring-switched claims, the point claims, the OOD claim,
/// the key vector's two claims and the group claim. `point_claims` and `ring` are on the zk stack's words. `key_words`
/// gives, from the powers, the weight the batched claim puts on the key block's words: the key parts of the data
/// claims' values and the two key claims (`verifier::zk::outer::opening_keys`). Level 0 runs on the weight written out.
pub fn open_zk(
    ps: &mut ProverState,
    committed: Committed,
    point_claims: &[StackClaim],
    ring: &RingSwitchOpen,
    map: RingMap,
    key_words: impl Fn(&[F192]) -> Vec<F192>,
) {
    let Committed {
        prover_data,
        log_n,
        log_inv_rate,
        ood,
        ood_value,
        zk,
    } = committed;
    let Some((message, zk, data_words)) = zk else {
        panic!("a zk opening is a zk-mode commitment's")
    };
    let config = verifier::derive_zk_config(log_n, log_inv_rate)
        .unwrap_or_else(|e| panic!("zk whir config for log_n={log_n}, log_inv_rate={log_inv_rate}: {e}"));
    let group = group_claim(ps, &message, log_n);
    let claims: Vec<&StackClaim> = point_claims.iter().chain([&ood]).collect();
    let n = ring.points.len() + claims.len() + verifier::zk::outer::ZK_EXTRA_CLAIMS;
    // The prover refuses a shape past the limit before it commits (`lean_vm_core`'s `zk_claims_fit`).
    assert!(n <= MAX_STACKED_CLAIMS);
    let lambdas = powers(ps.sample(), n);
    let weights = zk_checks::ClaimWeights {
        ring,
        map: &map,
        claims: &claims,
        key_words: &key_words,
        keys_offset: zk.keys_offset,
        log_n,
    };
    let mut dense = weights.batched(&lambdas[..n - 1]);
    let key_words_len = key_words(&lambdas[..n - 1]).len();
    let lane_vars = zk.lane_vars();
    let group_scale = lambdas[n - 1];
    for ((&lane, point), &c) in UNIFORM_LANES.iter().zip(&group.points).zip(&group.scales) {
        let eq = primitives::multilinear::eq_table(point);
        let scale = group_scale * c;
        for (d, &e) in dense[lane << lane_vars..][..eq.len()].iter_mut().zip(&eq) {
            *d += scale * e;
        }
    }
    // Lanes interleaved, coefficient by coefficient: word `x` of lane `l` at `x * 64 + l`, so that a round's pairs are
    // the lanes' low bits.
    let (stride, lane) = (1usize << INITIAL_FOLDING_FACTOR, 1usize << lane_vars);
    let transpose = |v: &(dyn Fn(usize) -> F192 + Sync)| -> Vec<F192> {
        parallel::map_collect(lane * stride, |i| v(i % stride * lane + i / stride))
    };
    let level0 = whir::Dense {
        f: transpose(&|i| F192::from(message[i])),
        w: transpose(&|i| dense[i]),
    };
    // Kept only for the check that the shown map gives the values sent.
    let message = zk_checks::CHECK_SHOWN.then_some(message);
    let rounds = RefCell::new(Vec::with_capacity(INITIAL_FOLDING_FACTOR));
    let check = |challenges: &[F192]| {
        let opening = zk_checks::Opening {
            stack: &zk,
            weights: &weights,
            weight: &dense,
            group_scale,
            group: &group,
            ood: &ood.low_point,
            data_words,
            key_words: key_words_len,
            fc: challenges,
        };
        if let Some(message) = &message {
            let sent: Vec<F192> = (rounds.borrow().iter().flatten().copied())
                .chain([group_scale * group.value, ood_value])
                .collect();
            zk_checks::assert_shown(&opening, message, &sent);
        }
        !zk_checks::forced() && zk_checks::zk_opening_ok(&opening)
    };
    let level0 = Sent {
        lanes: level0,
        messages: &rounds,
    };
    whir::open(ps, &config, level0, prover_data, Some(&check));
}

/// Level 0's lanes, keeping each round's message as it is sent, for [`zk_checks::assert_shown`].
struct Sent<'a, L> {
    lanes: L,
    messages: &'a RefCell<Vec<[F192; 2]>>,
}

impl<L: whir::FoldRounds> whir::FoldRounds for Sent<'_, L> {
    fn message(&mut self) -> [F192; 2] {
        let message = self.lanes.message();
        self.messages.borrow_mut().push(message);
        message
    }

    fn fold(&mut self, alpha: F192) {
        self.lanes.fold(alpha);
    }
}

impl<L: whir::Level0> whir::Level0 for Sent<'_, L> {
    fn finish(self) -> (Vec<F192>, Vec<F192>) {
        self.lanes.finish()
    }
}

/// Open the committed stack at every point claim, then the OOD sample's, and every ring-switched claim, in one WHIR
/// opening.
///
/// `stack` is the committed message, as given to [`commit`]; the opening frees it once level 0's rounds no longer read
/// it.
pub fn open(
    ps: &mut ProverState,
    committed: Committed,
    stack: Vec<F64>,
    point_claims: &[StackClaim],
    ring: &RingSwitchOpen,
) {
    let Committed {
        prover_data,
        log_n,
        log_inv_rate,
        ood,
        ood_value: _,
        zk,
    } = committed;
    assert!(zk.is_none(), "a zk stack opens with open_zk");
    let config = verifier::derive_config(log_n, log_inv_rate)
        .unwrap_or_else(|e| panic!("whir config for log_n={log_n}, log_inv_rate={log_inv_rate}: {e}"));
    let point_claims = [point_claims, &[ood]].concat();
    let qkeccak = 1usize << ring.qkeccak_vars();
    assert!(ring.offset.is_multiple_of(qkeccak), "q_keccak is aligned");
    assert!(ring.offset + qkeccak <= 1 << log_n, "q_keccak lies inside the stack");
    assert!(
        ring.points.iter().all(|point| point.len() == ring.qkeccak_vars()),
        "every ring claim is on q_keccak"
    );
    for StackClaim { offset, low_point } in &point_claims {
        assert!(
            offset + (1 << low_point.len()) <= 1 << log_n,
            "every claim lies inside the stack"
        );
    }
    assert!(ring.points.len() + point_claims.len() <= MAX_STACKED_CLAIMS);
    let RingMap(phi) = ring_map(ps);
    let lambdas = powers(ps.sample(), ring.points.len() + point_claims.len());
    let (ring_lambdas, point_lambdas) = lambdas.split_at(ring.points.len());
    let rings: Vec<RingWeight> = ring
        .points
        .iter()
        .zip(ring_lambdas)
        .map(|(point, &lambda)| RingWeight {
            phi: phi.map(|w| lambda * w),
            point: point.clone(),
        })
        .collect();

    let lane_vars = log_n - INITIAL_FOLDING_FACTOR;
    let (terms, a) = tracing::info_span!("Basis")
        .in_scope(|| basis::initial_basis(log_n, lane_vars, &point_claims, point_lambdas, ring.offset, &rings));
    whir::open(ps, &config, LaneRounds::new(stack, terms, a), prover_data, None);
}

#[cfg(test)]
mod tests {
    use super::basis::LOW_VARS;
    use super::*;
    use crate::whir::{Dense, FoldRounds};
    use primitives::multilinear::eq_table_serial;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// The OOD value sent is the zero-padded stack's MLE at the sampled point, written out one eq weight at a time.
    #[test]
    fn ood_value_is_the_padded_stack_evaluation() {
        let mut rng = StdRng::seed_from_u64(0x919);
        let (log_n, lane_vars) = (16, 10);
        let stack: Vec<F64> = (0..13 << lane_vars).map(|_| rng.random()).collect();
        let mut ps = ProverState::new([1; 4], [2; 4]);
        let StackClaim { offset, low_point } = commit(&mut ps, &stack, log_n, 1).ood;
        assert_eq!((offset, low_point.len()), (0, log_n));
        let naive: F192 = stack
            .iter()
            .enumerate()
            .map(|(j, &word)| {
                let eq = low_point.iter().enumerate().fold(F192::ONE, |w, (i, &p)| {
                    w * if (j >> i) & 1 == 1 { p } else { F192::ONE + p }
                });
                eq.mul_base(word)
            })
            .sum();
        let proof = ps.into_proof();
        assert_eq!(
            proof[proof.len() - 24..],
            verifier::E::new(naive.c0, naive.c1, naive.c2).to_bytes(),
            "the value is sent last"
        );
    }

    /// The level-0 rounds on the factored weight send the messages of the dense rounds on the transposed stack and
    /// dense weight, and leave the same lane and weight, across claims inside one lane and spanning lanes, strides
    /// above the lane bit, shared and distinct points, one over the whole stack past its lanes, runs of equal blocks,
    /// and a q_keccak ring both spanning lanes and selected by lane bits.
    #[test]
    fn projected_lane_rounds_match_the_dense_rounds() {
        const LANE_ROUNDS: usize = 6;
        let mut rng = StdRng::seed_from_u64(0xBA515);
        for (lane_vars, lanes_count, qkeccak_vars) in [
            (6usize, 1usize, 6usize),
            (6, 3, 7),
            (8, 13, 10),
            (8, 13, 8),
            (8, 5, 6),
            (10, 37, 12),
            (12, 5, 13),
            (14, 3, 15),
            (16, 3, 17),
        ] {
            let lane_block = 1usize << lane_vars;
            let mut stack: Vec<F64> = (0..lanes_count * lane_block).map(|_| rng.random()).collect();
            // Runs of equal blocks, which share their projections.
            for b in (1..stack.len() >> LOW_VARS).filter(|b| b % 4 != 0) {
                stack.copy_within((b - 1) << LOW_VARS..b << LOW_VARS, b << LOW_VARS);
            }
            let qkeccak_len = 1usize << qkeccak_vars;
            for offset in [0, qkeccak_len] {
                if offset + qkeccak_len > stack.len() {
                    continue;
                }
                let rings: Vec<RingWeight> = (0..2)
                    .map(|_| RingWeight {
                        phi: rng.random(),
                        point: (0..qkeccak_vars).map(|_| rng.random()).collect(),
                    })
                    .collect();
                let last_lane = (lanes_count - 1) * lane_block;
                let shared: Vec<F192> = (0..lane_vars).map(|_| rng.random()).collect();
                // Two claims on one low point at separated offsets: a pattern active on some blocks only.
                let separated: Vec<F192> = (0..10).map(|_| rng.random()).collect();
                let mut shapes = vec![
                    (1024, 10, Some(separated.clone())),
                    (6144, 10, Some(separated)),
                    (offset, qkeccak_vars, None),
                    (offset, qkeccak_vars, None),
                    (last_lane, lane_vars, Some(shared.clone())),
                    (0, lane_vars, Some(shared)),
                    (last_lane, lane_vars, None),
                    (8, 3, None),
                    (8, 3, None),
                    (0, 0, None),
                    (last_lane + 4, 2, None),
                ];
                for spanned in 1..=2 {
                    if lanes_count >= 1 << spanned {
                        shapes.push((0, lane_vars + spanned, None));
                    }
                }
                shapes.retain(|&(offset, vars, _)| offset + (1 << vars) <= stack.len());
                // The whole stack, past the committed lanes.
                shapes.push((0, lane_vars + LANE_ROUNDS, None));
                let claims: Vec<_> = shapes
                    .into_iter()
                    .map(|(offset, vars, point)| StackClaim {
                        offset,
                        low_point: point.unwrap_or_else(|| (0..vars).map(|_| rng.random()).collect()),
                    })
                    .collect();
                let lambdas: Vec<F192> = (0..claims.len()).map(|_| rng.random()).collect();

                // Oracle: the dense weight written out naively, one eq entry at a time.
                let mut dense = vec![F192::ZERO; lane_block << LANE_ROUNDS];
                for ring in &rings {
                    let eq = eq_table_serial(&ring.point);
                    for (d, &e) in dense[offset..offset + qkeccak_len].iter_mut().zip(&eq) {
                        *d += ring.apply(e);
                    }
                }
                for (claim, &lambda) in claims.iter().zip(&lambdas) {
                    let StackClaim { offset, low_point } = claim;
                    for j in 0..1usize << low_point.len() {
                        let w = low_point.iter().enumerate().fold(lambda, |w, (i, &p_i)| {
                            w * if (j >> i) & 1 == 1 { p_i } else { F192::ONE + p_i }
                        });
                        dense[offset + j] += w;
                    }
                }

                let (terms, a) =
                    basis::initial_basis(lane_vars + LANE_ROUNDS, lane_vars, &claims, &lambdas, offset, &rings);
                let mut lanes = LaneRounds::new(stack.clone(), terms, a);
                let context =
                    format!("lane_vars={lane_vars}, lanes={lanes_count}, qkeccak_vars={qkeccak_vars}, offset={offset}");
                // The reference: the stack and the weight coefficient by coefficient, lanes interleaved, the stack's
                // absent ones zero.
                let stride = 1usize << LANE_ROUNDS;
                let transpose = |v: &dyn Fn(usize) -> F192| -> Vec<F192> {
                    (0..lane_block * stride)
                        .map(|i| v(i % stride * lane_block + i / stride))
                        .collect()
                };
                let mut reference = Dense {
                    f: transpose(&|i| stack.get(i).map_or(F192::ZERO, |&word| F192::from(word))),
                    w: transpose(&|i| dense[i]),
                };
                for round in 0..LANE_ROUNDS {
                    let alpha = rng.random();
                    assert_eq!(lanes.message(), reference.message(), "{context}, round {round}");
                    reference.fold(alpha);
                    lanes.fold(alpha);
                }
                let (p, w) = lanes.finish();
                assert_eq!(p, reference.f, "{context}, lane");
                assert_eq!(w, reference.w, "{context}, weight");
            }
        }
    }
}
