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
//! After one grind, the prover samples the ring switch's map and then one batching challenge `lambda`, of which the
//! ring claims take the first powers and the point claims the next: the weight is `W = sum_k lambda^k W_k` (the
//! batching step of `thm:rbr`). The caller bound every claim's slices and value through the transcript already, so
//! none is observed here. `W` stays factored (`basis`), and level 0's fold rounds run on its terms (`whir_lanes`).

use primitives::field::{F64, F128, powers};
use primitives::multilinear::mle_eval_par;
use primitives::transcript::ProverState;

use crate::ring_switch::{self, RingWeight};
use crate::whir::{self, ProverData};
use crate::whir_lanes::LaneRounds;
use crate::zk_checks;
use verifier::zk::{RANDOM_GROUP, ZkRandomness, ZkStack};
use verifier::{BATCH_GRINDING_BITS, INITIAL_FOLDING_FACTOR, MAX_STACKED_CLAIMS, OOD_GRINDING_BITS};

mod basis;

pub(crate) use basis::{LOW_VARS, Terms};

/// A point claim on the stack: `eq(low_point, .)` on the aligned slice `[offset, offset + 2^|low_point|)`; `offset`
/// must be a multiple of `2^|low_point|`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StackClaim {
    pub offset: usize,
    pub low_point: Vec<F128>,
}

/// The ring-switched claims, all on the slice `q_keccak = stack[offset..offset + 2^qkeccak_vars]`, `offset` a multiple
/// of its length: per claim, the point of its 64 bit slices, which has `qkeccak_vars` coordinates. The caller sends
/// and checks the slices itself (the Keccak reduction checks them against its last claim), so the opening only binds
/// them to the commitment.
#[derive(Clone, Debug)]
pub struct RingSwitchOpen {
    pub offset: usize,
    pub points: Vec<Vec<F128>>,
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
    /// A zk-mode commitment's message: the data, the zero lanes and the random group, which [`open`] folds in place of
    /// its caller's stack.
    zk_message: Option<Vec<F64>>,
    /// A zk-mode commitment's layout.
    zk: Option<ZkStack>,
}

/// Commit to the `2^log_n`-word stack whose lane blocks that carry data are `stack` at rate `2^-log_inv_rate`, send
/// the root, and take the OOD sample.
///
/// The level-0 commitment takes no OOD points inside the opening, so on its own it binds a list of up to `L_0`
/// stacks. Right after its root comes its OOD sample: grind, sample `z` of the stack's `m` variables, then send the
/// stack's MLE at `z`. Two list members that differ collide there with probability at most `m / q`: the sample fails
/// to bind with at most `C(L_0, 2) m / q`, and every later challenge faces one candidate.
pub fn commit(ps: &mut ProverState, stack: &[F64], log_n: usize, log_inv_rate: usize) -> Committed {
    let prover_data = whir::commit(stack, log_n, log_inv_rate);
    ps.add_root(&prover_data.root());
    ps.grind(OOD_GRINDING_BITS);
    let low_point = ps.sample_vec(log_n);
    ps.add_scalar(tracing::info_span!("OOD").in_scope(|| mle_eval_par(stack, &low_point)));
    Committed {
        prover_data,
        log_n,
        log_inv_rate,
        ood: StackClaim { offset: 0, low_point },
        zk_message: None,
        zk: None,
    }
}

/// [`commit`] in zk mode (`doc/zk-mode.md`, "Commit"): the stack `zk` lays out, its data `stack` from its data lane,
/// its uniform lanes, every committed lane padded, every level-0 leaf salted, the randomness drawn from `rng` in the
/// note's order: the uniform lanes' words, lane by lane, then each committed lane's padding, lane 0 first, then each
/// leaf's salt, leaf 0 first.
pub fn commit_zk(
    ps: &mut ProverState,
    stack: &[F64],
    zk: ZkStack,
    log_inv_rate: usize,
    rng: &mut dyn ZkRandomness,
) -> Committed {
    let log_n = zk.stack_log;
    let lane = 1usize << (log_n - INITIAL_FOLDING_FACTOR);
    let npad = verifier::derive_zk_config(log_n, log_inv_rate)
        .unwrap_or_else(|e| panic!("zk whir config for log_n={log_n}, log_inv_rate={log_inv_rate}: {e}"))
        .padding;
    let mut message = vec![F64::ZERO; zk.lanes() * lane];
    let data = zk.data_lane() * lane;
    let random = zk.random_lanes();
    assert!(
        random
            .iter()
            .all(|&l| data + stack.len() <= l * lane || l * lane < data),
        "the data fits between the uniform lanes"
    );
    message[data..][..stack.len()].copy_from_slice(stack);
    for l in random {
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
    ps.grind(OOD_GRINDING_BITS);
    let low_point = ps.sample_vec(log_n);
    ps.add_scalar(tracing::info_span!("OOD").in_scope(|| mle_eval_par(&message, &low_point)));
    Committed {
        prover_data,
        log_n,
        log_inv_rate,
        ood: StackClaim { offset: 0, low_point },
        zk_message: Some(message),
        zk: Some(zk),
    }
}

/// The key commitment's claim on its random group (`doc/zk-mode.md`, "The group claim"): a point of the group's
/// aligned slice, the group's value there, sent, and the grind before the batching challenge. Returns the claim.
fn group_claim(ps: &mut ProverState, message: &[F64], log_n: usize, group: usize) -> StackClaim {
    let lane_vars = log_n - INITIAL_FOLDING_FACTOR;
    let offset = group << lane_vars;
    let low_point = ps.sample_vec(lane_vars + 2);
    ps.add_scalar(mle_eval_par(
        &message[offset..][..RANDOM_GROUP << lane_vars],
        &low_point,
    ));
    ps.grind(BATCH_GRINDING_BITS);
    StackClaim { offset, low_point }
}

/// Open the key commitment (`commit_zk` with the key layout) at linear claims of any weight: each `weights[k]` is a
/// weight on the key words, which start at the layout's data lane. The OOD sample's claim follows them, then the
/// group's. Level 0 runs on the weight written out, so the stack is small. Its messages are in the clear.
pub fn open_dense(ps: &mut ProverState, committed: Committed, weights: &[Vec<F128>]) {
    let Committed {
        prover_data,
        log_n,
        log_inv_rate,
        ood,
        zk_message,
        zk,
    } = committed;
    let (Some(message), Some(zk)) = (zk_message, zk) else {
        panic!("a dense opening is a zk-mode commitment's")
    };
    assert!(zk.keys, "a dense opening is the key commitment's");
    let config = verifier::derive_zk_config(log_n, log_inv_rate)
        .unwrap_or_else(|e| panic!("zk whir config for log_n={log_n}, log_inv_rate={log_inv_rate}: {e}"));
    let group = group_claim(ps, &message, log_n, zk.group);
    let lambdas = powers(ps.sample(), weights.len() + 2);
    let mut dense = vec![F128::ZERO; 1 << log_n];
    let data = zk.data_lane() << (log_n - INITIAL_FOLDING_FACTOR);
    for (weight, &lambda) in weights.iter().zip(&lambdas) {
        for (d, &w) in dense[data..].iter_mut().zip(weight) {
            *d += lambda * w;
        }
    }
    for (claim, &lambda) in [&ood, &group].into_iter().zip(&lambdas[weights.len()..]) {
        let eq = primitives::multilinear::eq_table(&claim.low_point);
        for (d, &e) in dense[claim.offset..][..eq.len()].iter_mut().zip(&eq) {
            *d += lambda * e;
        }
    }
    // Lanes interleaved, coefficient by coefficient: word `x` of lane `l` at `x * 64 + l`.
    let (stride, lane) = (
        1usize << INITIAL_FOLDING_FACTOR,
        1usize << (log_n - INITIAL_FOLDING_FACTOR),
    );
    let transpose = |v: &dyn Fn(usize) -> F128| -> Vec<F128> {
        (0..lane * stride).map(|i| v(i % stride * lane + i / stride)).collect()
    };
    let level0 = whir::Dense {
        f: transpose(&|i| message.get(i).map_or(F128::ZERO, |&word| F128::from(word))),
        w: transpose(&|i| dense[i]),
        stride,
    };
    let low_weight = level0.w[..zk_checks::KEY_CHECK_WEIGHT_COEFFICIENTS * stride].to_vec();
    let kappa = log_n - INITIAL_FOLDING_FACTOR;
    assert_eq!(group.offset, 0, "the key commitment's group is lanes 0 to 3");
    let check = |challenges: &[whir::FoldChallenges]| {
        zk_checks::key_opening_ok(challenges, kappa, &low_weight, &ood.low_point, &group.low_point)
    };
    whir::open(ps, &config, level0, prover_data, false, Some(&check));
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
        zk_message,
        zk,
    } = committed;
    let config = match zk_message {
        Some(_) => verifier::derive_zk_config(log_n, log_inv_rate),
        None => verifier::derive_config(log_n, log_inv_rate),
    }
    .unwrap_or_else(|e| panic!("whir config for log_n={log_n}, log_inv_rate={log_inv_rate}: {e}"));
    let stack = zk_message.unwrap_or(stack);
    let z0 = ood.low_point.clone();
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
    // One grind covers the map's challenges and lambda: one verifier message.
    ps.grind(BATCH_GRINDING_BITS);
    let phi = ring_switch::coordinate_weights(&std::array::from_fn(|_| ps.sample()));
    assert!(zk.is_none_or(|zk| !zk.keys), "the key commitment opens with open_dense");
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
    let check = zk.map(|zk| {
        move |challenges: &[whir::FoldChallenges]| {
            !zk_checks::forced() && zk_checks::stack_opening_ok(challenges, lane_vars, zk.group, &z0)
        }
    });
    let check = check.as_ref().map(|c| c as &whir::HidingCheck<'_>);
    whir::open(
        ps,
        &config,
        LaneRounds::new(stack, terms, a),
        prover_data,
        zk.is_some(),
        check,
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::whir::{Dense, FoldChallenges, FoldRounds};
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
        let naive: F128 = stack
            .iter()
            .enumerate()
            .map(|(j, &word)| {
                let eq = low_point.iter().enumerate().fold(F128::ONE, |w, (i, &p)| {
                    w * if (j >> i) & 1 == 1 { p } else { F128::ONE + p }
                });
                eq.mul_base(word)
            })
            .sum();
        let proof = ps.into_proof();
        assert_eq!(
            proof[proof.len() - 16..],
            verifier::E::new(naive.c0, naive.c1).to_bytes(),
            "the value is sent last"
        );
    }

    /// The level-0 rounds on the factored weight send the tables of the dense rounds on the transposed stack and dense
    /// weight, and leave the same lane and weight, across claims inside one lane and spanning lanes, strides above the
    /// lane bit, shared and distinct points, one over the whole stack past its lanes, runs of equal blocks, and a
    /// q_keccak ring both spanning lanes and selected by lane bits.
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
                let shared: Vec<F128> = (0..lane_vars).map(|_| rng.random()).collect();
                // Two claims on one low point at separated offsets: a pattern active on some blocks only.
                let separated: Vec<F128> = (0..10).map(|_| rng.random()).collect();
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
                let lambdas: Vec<F128> = (0..claims.len()).map(|_| rng.random()).collect();

                // Oracle: the dense weight written out naively, one eq entry at a time.
                let mut dense = vec![F128::ZERO; lane_block << LANE_ROUNDS];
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
                            w * if (j >> i) & 1 == 1 { p_i } else { F128::ONE + p_i }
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
                let transpose = |v: &dyn Fn(usize) -> F128| -> Vec<F128> {
                    (0..lane_block * stride)
                        .map(|i| v(i % stride * lane_block + i / stride))
                        .collect()
                };
                let mut reference = Dense {
                    f: transpose(&|i| stack.get(i).map_or(F128::ZERO, |&word| F128::from(word))),
                    w: transpose(&|i| dense[i]),
                    stride,
                };
                for round in 0..LANE_ROUNDS {
                    let ch = FoldChallenges {
                        alpha: rng.random(),
                        beta: rng.random(),
                    };
                    assert_eq!(lanes.table(), reference.table(), "{context}, round {round}");
                    reference.fold(&ch);
                    lanes.fold(&ch);
                }
                let (p, w) = lanes.finish();
                assert_eq!(p, reference.f, "{context}, lane");
                assert_eq!(w, reference.w, "{context}, weight");
            }
        }
    }
}
