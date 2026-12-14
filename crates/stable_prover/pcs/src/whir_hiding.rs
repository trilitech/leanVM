//! What a zk-mode level 0 reveals of the stack, as a linear model (`doc/zk-mode.md`, "What level 0 hides").
//!
//! Fix the challenges. Every value level 0 reveals is then a `K`-linear function of the committed words and the
//! paddings. Split those into the data words and the random ones (the random lanes and the paddings): the revealed
//! vector is `A_d d + A_r r`, `r` uniform, so its distribution depends on the data only through the class of `A_d d`
//! modulo the image of `A_r`. When the claims' values are public (the zk stack's), the simulator knows `P d` too,
//! and the values hide the rest of the data exactly when `A_d d` lies in the image of `A_r` whenever `P d = 0`, that
//! is when `rank [[A_r, A_d], [0, P]] = rank A_r + rank P`. The difference is the number of `K` words of the data the
//! values reveal beyond the public claims: the leak.

use super::tests::{novel_x, rank};
use super::*;
use crate::zk_checks::{folded_columns, level0, nullspace};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::Subspace;

const LANES: usize = 1 << INITIAL_FOLDING_FACTOR;

/// A level-0 lane's content.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Role {
    /// The witness: what must stay hidden.
    Data,
    /// Uniform words drawn by the prover.
    Random,
    /// Committed, padded, but zero.
    Zero,
    /// Not committed.
    Absent,
}

/// Which level-0 values the verifier sees in the clear.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Reveal {
    /// The six lane-fold rounds' tables.
    pub(super) tables: bool,
    /// `f^(1)`'s low part (the next level's message).
    pub(super) low: bool,
    /// `f^(1)`'s high part.
    pub(super) high: bool,
    /// The group claim's value, when there is a group claim.
    pub(super) mu: bool,
    /// The OOD answer.
    pub(super) ood: bool,
    /// The opened rows at this many points, and `padfold` when `padfold`.
    pub(super) rows: usize,
    pub(super) padfold: bool,
}

pub(super) struct Model {
    pub(super) kappa: usize,
    pub(super) roles: [Role; LANES],
    /// Claims of random weight on the data words.
    pub(super) data_claims: usize,
    /// Instead, claims shaped as a proof's ([`ClaimBlocks`]).
    pub(super) claim_blocks: Option<ClaimBlocks>,
    /// Whether those claims' values are public.
    pub(super) public_claims: bool,
    /// The group claim's aligned slice, `(first lane, log2 lanes)`.
    pub(super) group_claim: Option<(usize, usize)>,
    /// Instead, a group claim on these lanes: `eq(p, .)` on each lane's words, times a random scalar per lane.
    pub(super) group_lanes: Option<Vec<usize>>,
    pub(super) reveal: Reveal,
    /// Coefficients of each committed lane's padding.
    pub(super) npad: usize,
}

/// Claims shaped as a zk proof's: claim `i` is `eq(p_i, .)` on the words of each lane of `blocks[i]` (a column's
/// block), times a random scalar per lane, plus random weights on the `keys` lanes (its value's key part, pulled back
/// onto the key block).
#[derive(Clone, Debug)]
pub(super) struct ClaimBlocks {
    pub(super) blocks: Vec<Vec<usize>>,
    pub(super) keys: Vec<usize>,
}

impl Model {
    fn claims(&self) -> usize {
        self.claim_blocks
            .as_ref()
            .map_or(self.data_claims, |claims| claims.blocks.len())
    }

    fn committed(&self, lane: usize) -> bool {
        self.roles[lane] != Role::Absent
    }

    /// The leak, in `K` words, at random challenges.
    pub(super) fn leak(&self, rng: &mut StdRng) -> usize {
        let mut e = || F128::from_limbs([rng.random(), rng.random()]);
        let kappa = self.kappa;
        let lane = 1usize << kappa;
        let words = lane * LANES;
        let z0: Vec<F128> = (0..kappa + INITIAL_FOLDING_FACTOR).map(|_| e()).collect();
        let eq_z0 = eq_table(&z0);
        let claim_weights: Vec<Vec<F128>> = match &self.claim_blocks {
            None => (0..self.data_claims)
                .map(|_| {
                    (0..words)
                        .map(|i| {
                            if self.roles[i / lane] == Role::Data {
                                e()
                            } else {
                                F128::ZERO
                            }
                        })
                        .collect()
                })
                .collect(),
            Some(ClaimBlocks { blocks, keys }) => blocks
                .iter()
                .map(|block| {
                    let eq = eq_table(&(0..kappa).map(|_| e()).collect::<Vec<_>>());
                    let scale: Vec<F128> = (0..LANES).map(|_| e()).collect();
                    (0..words)
                        .map(|i| match i / lane {
                            l if block.contains(&l) => scale[l] * eq[i % lane],
                            l if keys.contains(&l) => e(),
                            _ => F128::ZERO,
                        })
                        .collect()
                })
                .collect(),
        };
        let lanes_group = self.group_lanes.as_ref().map(|lanes| {
            let eq = eq_table(&(0..kappa).map(|_| e()).collect::<Vec<_>>());
            let scale: Vec<F128> = (0..LANES).map(|_| e()).collect();
            let weight: Vec<F128> = (0..words)
                .map(|i| {
                    if lanes.contains(&(i / lane)) {
                        scale[i / lane] * eq[i % lane]
                    } else {
                        F128::ZERO
                    }
                })
                .collect();
            (0, weight)
        });
        let group = lanes_group.or_else(|| {
            self.group_claim.map(|(first, log)| {
                let p: Vec<F128> = (0..kappa + log).map(|_| e()).collect();
                (first * lane, eq_table(&p))
            })
        });
        let lambdas: Vec<F128> = (0..self.claims() + 2).map(|_| e()).collect();
        let challenges: Vec<FoldChallenges> = (0..INITIAL_FOLDING_FACTOR)
            .map(|_| FoldChallenges { alpha: e(), beta: e() })
            .collect();
        let log_domain = kappa + 1;
        let mut points: Vec<usize> = Vec::new();
        while points.len() < self.reveal.rows {
            let x = rng.random_range(0..1usize << log_domain);
            if !points.contains(&x) {
                points.push(x);
            }
        }
        let subspace = Subspace::new(log_domain);
        let what: Vec<Vec<F64>> = points
            .iter()
            .map(|&x| {
                subspace
                    .at(verifier::K(x as u64))
                    .into_iter()
                    .map(|k| F64(k.0))
                    .collect()
            })
            .collect();
        // The verifier's own multiplier `M(x)`, the code's.
        let what_s = Subspace::new(kappa).at(verifier::K(1 << log_domain));
        let factor: Vec<F64> = points
            .iter()
            .map(|&x| {
                let what_x = Subspace::new(kappa).at(verifier::K(x as u64));
                F64(verifier::zk_padding_factor(&what_x[..=kappa], &what_s[..=kappa]).0)
            })
            .collect();

        let mut weight = vec![F128::ZERO; words];
        for (i, w) in weight.iter_mut().enumerate() {
            *w = lambdas[0] * eq_z0[i];
            for (c, &l) in claim_weights.iter().zip(&lambdas[2..]) {
                *w += l * c[i];
            }
        }
        if let Some((offset, eq)) = &group {
            for (w, &q) in weight[*offset..][..eq.len()].iter_mut().zip(eq) {
                *w += lambdas[1] * q;
            }
        }
        // Lanes interleaved, coefficient by coefficient: word `x` of lane `l` at `x * 64 + l`.
        let transpose =
            |v: &dyn Fn(usize) -> F128| -> Vec<F128> { (0..words).map(|i| v(i % LANES * lane + i / LANES)).collect() };
        let w = transpose(&|i| weight[i]);
        let limbs = |v: &[F128]| v.iter().flat_map(|v| v.to_limbs().map(F64)).collect::<Vec<F64>>();

        // A stack word's column: everything but the paddings' share.
        let word_column = |i: usize| -> (Vec<F64>, Vec<F64>) {
            let mut dense = Dense {
                f: transpose(&|j| if j == i { F128::ONE } else { F128::ZERO }),
                w: w.clone(),
                stride: LANES,
            };
            let mut revealed = Vec::new();
            for ch in &challenges {
                let table = dense.table();
                if self.reveal.tables {
                    revealed.extend(table);
                }
                dense.fold(ch);
            }
            let (low, high) = dense.f.split_at(lane);
            if self.reveal.low {
                revealed.extend(low);
            }
            if self.reveal.high {
                revealed.extend(high);
            }
            if let (true, Some((offset, eq))) = (self.reveal.mu, &group) {
                revealed.push(
                    i.checked_sub(*offset)
                        .and_then(|k| eq.get(k))
                        .copied()
                        .unwrap_or_default(),
                );
            }
            if self.reveal.ood {
                revealed.push(eq_z0[i]);
            }
            let mut out = limbs(&revealed);
            // The opened symbols: lane `l`'s at each point, `X_c(x)` for its word `c`.
            for what in &what {
                for l in (0..LANES).filter(|&l| self.committed(l)) {
                    out.push(if l == i / lane {
                        novel_x(i % lane, what)
                    } else {
                        F64::ZERO
                    });
                }
            }
            if self.reveal.padfold {
                out.extend(vec![F64::ZERO; 2 * (self.npad + INITIAL_FOLDING_FACTOR)]);
            }
            let public: Vec<F128> = claim_weights.iter().map(|c| c[i]).collect();
            (out, limbs(&public))
        };
        // A padding word's column: the opened symbols and `padfold`.
        let pad_column = |l: usize, j: usize| -> (Vec<F64>, Vec<F64>) {
            let tables = if self.reveal.tables {
                8 * INITIAL_FOLDING_FACTOR
            } else {
                0
            };
            let f1 = 2 * (usize::from(self.reveal.low) * lane + usize::from(self.reveal.high) * INITIAL_FOLDING_FACTOR);
            let scalars = 2 * (usize::from(self.reveal.mu && group.is_some()) + usize::from(self.reveal.ood));
            let mut out = vec![F64::ZERO; tables + f1 + scalars];
            for (what, &m) in what.iter().zip(&factor) {
                for k in (0..LANES).filter(|&k| self.committed(k)) {
                    out.push(if k == l { m * novel_x(j, what) } else { F64::ZERO });
                }
            }
            if self.reveal.padfold {
                let mut pads = vec![F64::ZERO; LANES * self.npad];
                pads[l * self.npad + j] = F64::ONE;
                out.extend(limbs(&fold_pads(&pads, self.npad, &challenges)));
            }
            (out, vec![F64::ZERO; 2 * self.claims()])
        };

        let (mut random, mut data, mut public) = (Vec::new(), Vec::new(), Vec::new());
        for i in 0..words {
            match self.roles[i / lane] {
                Role::Data => {
                    let (column, p) = word_column(i);
                    public.push(p.clone());
                    data.push([column, p].concat());
                }
                Role::Random => random.push(word_column(i).0),
                Role::Zero | Role::Absent => {}
            }
        }
        if self.reveal.rows > 0 || self.reveal.padfold {
            for l in (0..LANES).filter(|&l| self.committed(l)) {
                for j in 0..self.npad {
                    random.push(pad_column(l, j).0);
                }
            }
        }
        let public_rank = if self.public_claims { rank(public) } else { 0 };
        let p_words = 2 * self.claims();
        let full: Vec<Vec<F64>> = random
            .iter()
            .map(|c| [c.clone(), vec![F64::ZERO; p_words]].concat())
            .chain(data.into_iter().map(|c| {
                if self.public_claims {
                    c
                } else {
                    [c[..c.len() - p_words].to_vec(), vec![F64::ZERO; p_words]].concat()
                }
            }))
            .collect();
        rank(full) - rank(random) - public_rank
    }
}

/// The zk stack's lanes (`verifier::zk::zk_stack`): its uniform lanes, `d` lanes of data (the plain stack's and the
/// key vector's, both secret) in the lowest lanes they leave, every other lane zero. Every lane is committed.
pub(super) fn zk_roles(d: usize) -> [Role; LANES] {
    let mut roles = [Role::Zero; LANES];
    for lane in verifier::zk::UNIFORM_LANES {
        roles[lane] = Role::Random;
    }
    let free: Vec<usize> = (0..LANES).filter(|&l| roles[l] == Role::Zero).take(d).collect();
    for lane in free {
        roles[lane] = Role::Data;
    }
    roles
}

/// The stack as the two-commitment design laid it out: data lanes `0..d`, zero lanes up to the group at
/// `4 ceil(d / 4)`, the lanes past it absent.
fn two_commitment_roles(d: usize) -> [Role; LANES] {
    let g = d.next_multiple_of(4);
    std::array::from_fn(|l| match l {
        l if l < d => Role::Data,
        l if l < g => Role::Zero,
        l if l < g + 4 => Role::Random,
        _ => Role::Absent,
    })
}

const EVERYTHING: Reveal = Reveal {
    tables: true,
    low: true,
    high: true,
    mu: true,
    ood: true,
    rows: 4,
    padfold: true,
};

/// The opening in the clear, its claims' values public, with a group claim on `group` lanes (the zk stack's: on
/// every uniform lane) or on an aligned slice (`slice`, the two-commitment design's).
fn clear_model(kappa: usize, roles: [Role; LANES], group: Option<Vec<usize>>, slice: Option<(usize, usize)>) -> Model {
    Model {
        kappa,
        roles,
        data_claims: 3,
        claim_blocks: None,
        public_claims: true,
        group_claim: slice,
        group_lanes: group,
        reveal: EVERYTHING,
        npad: 6,
    }
}

fn uniform() -> Option<Vec<usize>> {
    Some(verifier::zk::UNIFORM_LANES.to_vec())
}

/// The zk stack's opening sends every level-0 message in the clear, its claims' values public (the data claims' moved
/// onto the keys, `doc/zk-mode.md`, "The stack's opening in zk mode"). With its uniform lanes and its group claim, the
/// tables, the folded lane (low and high), the group claim's value, the OOD answer, the opened rows and `padfold`,
/// jointly, reveal nothing of the data and the keys past the claims' values, at every data lane count the layout
/// admits.
#[test]
fn the_zk_opening_reveals_nothing_past_its_claims() {
    let mut rng = StdRng::seed_from_u64(0x4E7);
    for d in 1..=LANES - verifier::zk::UNIFORM_LANES.len() {
        assert_eq!(
            clear_model(4, zk_roles(d), uniform(), None).leak(&mut rng),
            0,
            "kappa 4, {d} data lanes"
        );
    }
    for d in [1usize, 13, 40, 56] {
        assert_eq!(
            clear_model(5, zk_roles(d), uniform(), None).leak(&mut rng),
            0,
            "kappa 5, {d} data lanes"
        );
    }
}

/// Each part of the layout is needed: without the group claim, with it on lanes `0..4` only (the two-commitment
/// design's key commitment's), with the late lanes in one quad, with two late lanes, or with the group after the data
/// as the two-commitment stack had it, the clear opening leaks.
#[test]
fn the_zk_opening_needs_each_part_of_its_layout() {
    let mut rng = StdRng::seed_from_u64(0xB17);
    let mut leaks = |roles: [Role; LANES], group: Option<Vec<usize>>, slice: Option<(usize, usize)>| {
        clear_model(4, roles, group, slice).leak(&mut rng) > 0
    };
    for d in [13usize, 40] {
        assert!(leaks(zk_roles(d), None, None), "no group claim, {d} lanes");
        let mut one_quad = zk_roles(d);
        for lane in [51, 55, 59] {
            one_quad[lane] = Role::Zero;
        }
        for lane in [60, 61, 62] {
            one_quad[lane] = Role::Random;
        }
        let one_quad_group = Some(vec![0, 1, 2, 3, 60, 61, 62, 63]);
        assert!(leaks(one_quad, one_quad_group, None), "one quad, {d} lanes");
        let g = d.next_multiple_of(4);
        assert!(
            leaks(two_commitment_roles(d), Some((g..g + 4).collect()), None),
            "the two-commitment layout, {d} lanes"
        );
    }
    // The group claim on lanes `0..4` alone leaves the late lanes only the OOD claim's `eq` weight: it leaks while the
    // data stays below lane 32, so that no claim of random weight reaches the upper half.
    assert!(leaks(zk_roles(13), None, Some((0, 2))), "the group claim on 0..4");
    // Two late lanes leak at every size; three do not in the model, and the layout keeps a fourth for margin.
    let mut two = zk_roles(40);
    for lane in [51, 55] {
        two[lane] = Role::Zero;
    }
    assert!(leaks(two, Some(vec![0, 1, 2, 3, 59, 63]), None), "two late lanes");
}

/// The two-commitment design's stack opening, which hid its tables, high part and `padfold` under keys, revealed
/// nothing in the model either; the high part in the clear leaked. Kept as the model's control.
#[test]
fn the_hidden_stack_opening_hid_its_data() {
    let mut rng = StdRng::seed_from_u64(0x5AC);
    let revealed = Reveal {
        low: true,
        ood: true,
        rows: 4,
        ..Default::default()
    };
    let model = |d: usize, reveal: Reveal| Model {
        kappa: 5,
        roles: two_commitment_roles(d),
        data_claims: 2,
        claim_blocks: None,
        public_claims: false,
        group_claim: None,
        group_lanes: None,
        reveal,
        npad: 6,
    };
    for d in [1usize, 7, 33] {
        assert_eq!(model(d, revealed).leak(&mut rng), 0, "{d} data lanes");
        let with_high = Reveal { high: true, ..revealed };
        assert!(
            model(d, with_high).leak(&mut rng) > 0,
            "the high part leaks, {d} data lanes"
        );
    }
}

/// The zk opening at a real size, on the kernel of its folded lane: what the tables, the group claim's value and the
/// OOD answer show of the lanes' words of coefficient below `t` that the folded lane does not. Returns the rank of the
/// uniform lanes' map onto the folded lane, the `K`-rank of (tables, group value, OOD) on the uniform lanes' kernel,
/// and the same on the kernel of every lane with the claims' values zero. The claims are three of random weight on
/// every data lane, or, given `blocks`, shaped as a proof's ([`ClaimBlocks`]).
fn zk_kernel_ranks(
    kappa: usize,
    t: usize,
    powers: bool,
    blocks: Option<&ClaimBlocks>,
    rng: &mut StdRng,
) -> (usize, usize, usize) {
    let mut e = || F128::from_limbs([rng.random(), rng.random()]);
    let challenges: Vec<FoldChallenges> = (0..INITIAL_FOLDING_FACTOR)
        .map(|_| FoldChallenges { alpha: e(), beta: e() })
        .collect();
    let len = (t + INITIAL_FOLDING_FACTOR + 2) * LANES;
    let z0: Vec<F128> = (0..kappa + INITIAL_FOLDING_FACTOR).map(|_| e()).collect();
    let p: Vec<F128> = (0..kappa).map(|_| e()).collect();
    let uniform = verifier::zk::UNIFORM_LANES;
    let scales: Vec<F128> = (0..LANES).map(|_| e()).collect();
    let group_at = |u: usize, c: usize| {
        if uniform.contains(&u) {
            scales[u] * crate::zk_checks::eq_at(&p, c)
        } else {
            F128::ZERO
        }
    };
    let data = |u: usize| !uniform.contains(&u);
    // The claims' weights on the low coefficients, lanes interleaved.
    let claims: Vec<Vec<F128>> = match blocks {
        None => (0..3)
            .map(|_| {
                (0..len)
                    .map(|j| if data(j % LANES) { e() } else { F128::ZERO })
                    .collect()
            })
            .collect(),
        Some(ClaimBlocks { blocks, keys }) => blocks
            .iter()
            .map(|block| {
                let p: Vec<F128> = (0..kappa).map(|_| e()).collect();
                let scale: Vec<F128> = (0..LANES).map(|_| e()).collect();
                (0..len)
                    .map(|j| match (j / LANES, j % LANES) {
                        (c, u) if block.contains(&u) => scale[u] * crate::zk_checks::eq_at(&p, c),
                        (_, u) if keys.contains(&u) => e(),
                        _ => F128::ZERO,
                    })
                    .collect()
            })
            .collect(),
    };
    let n = claims.len();
    let lambda: Vec<F128> = if powers {
        let l = e();
        primitives::field::powers(l, n + 2)
    } else {
        (0..n + 2).map(|_| e()).collect()
    };
    let eq_at = crate::zk_checks::eq_at;
    let weight: Vec<F128> = (0..len)
        .map(|j| {
            let (c, u) = (j / LANES, j % LANES);
            let index = (u << kappa) + c;
            (claims.iter().zip(&lambda)).fold(
                lambda[n] * eq_at(&z0, index) + lambda[n + 1] * group_at(u, c),
                |w, (c, &l)| w + l * c[j],
            )
        })
        .collect();
    let limbs = |v: &[F128]| v.iter().flat_map(|v| v.to_limbs().map(F64)).collect::<Vec<F64>>();
    let unit = |u: usize, c: usize| {
        let mut f = vec![F128::ZERO; len];
        f[c * LANES + u] = F128::ONE;
        let (mut shown, folded) = level0(f, &weight, &challenges);
        let index = (u << kappa) + c;
        shown.push(group_at(u, c));
        shown.push(eq_at(&z0, index));
        let values: Vec<F128> = claims.iter().map(|w| w[c * LANES + u]).collect();
        (limbs(&folded), shown, values)
    };
    let kernel = |lanes: &[usize]| {
        let units: Vec<_> = (lanes.iter())
            .flat_map(|&u| (0..t).map(move |c| (u, c)))
            .map(|(u, c)| unit(u, c))
            .collect();
        let columns: Vec<Vec<F64>> = units.iter().map(|unit| unit.0.clone()).collect();
        let base = rank(columns.clone());
        let combos: Vec<(Vec<F64>, Vec<F64>)> = nullspace(&columns)
            .iter()
            .map(|k| {
                let mut shown = vec![F128::ZERO; units[0].1.len()];
                let mut values = vec![F128::ZERO; claims.len()];
                for (&x, (_, s, v)) in k.iter().zip(&units).filter(|(x, _)| **x != F64::ZERO) {
                    for (o, &w) in shown.iter_mut().zip(s).chain(values.iter_mut().zip(v)) {
                        *o += w.mul_base(x);
                    }
                }
                (limbs(&shown), limbs(&values))
            })
            .collect();
        let with_claims = rank(combos.iter().map(|(s, v)| [s.clone(), v.clone()].concat()).collect());
        let claims_only = rank(combos.iter().map(|(_, v)| v.clone()).collect());
        (base, with_claims - claims_only)
    };
    let (base, random) = kernel(&uniform);
    let (all_base, both) = kernel(&(0..LANES).collect::<Vec<_>>());
    assert_eq!(base, all_base, "the uniform lanes reach every folded lane the lanes do");
    (base, random, both)
}

/// The zk opening at real sizes (`doc/zk-mode.md`, Lemma K'): the uniform lanes' words below coefficient `t = 32` map
/// onto every folded lane (`2t + 11` words: degree `t + 5`, its top coefficient in `K prod beta`), and on the kernel
/// of that map the tables, the group claim's value and the OOD answer reach rank 50, the most any kernel vector
/// allows: 52 words less the claim after the last round, which the kernel makes zero. The data's and keys' words show
/// no more: the leak is nothing.
#[test]
fn the_zk_opening_hides_at_real_sizes() {
    let mut rng = StdRng::seed_from_u64(0xA11);
    for kappa in [10usize, 12] {
        for powers in [true, false] {
            let (base, random, both) = zk_kernel_ranks(kappa, 32, powers, None, &mut rng);
            eprintln!("kappa {kappa} powers {powers}: base {base}, uniform {random}, with data {both}");
            assert_eq!(base, 2 * 32 + 11);
            assert_eq!(random, crate::zk_checks::ZK_KERNEL_RANK);
            assert_eq!(both, random);
        }
    }
}

/// As [`the_zk_opening_hides_at_real_sizes`], with claims shaped as a proof's: each `eq` on a block's lanes, the key
/// lane's words under random weights (the claims' values pulled back onto the keys), at three layouts the lane map
/// gives (the independent review's).
#[test]
fn the_zk_opening_hides_proof_shaped_claims_at_real_sizes() {
    let mut rng = StdRng::seed_from_u64(0xFACE);
    let layouts = [
        (
            10usize,
            5usize,
            vec![vec![16usize, 17, 18, 19], vec![8], vec![40, 41], vec![62]],
        ),
        (10, 48, vec![vec![4], vec![20, 21], vec![9]]),
        (12, 62, vec![vec![4, 5, 6, 7], vec![16], vec![17], vec![30], vec![60]]),
    ];
    for (kappa, key_lane, blocks) in layouts {
        let claims = ClaimBlocks {
            blocks,
            keys: vec![key_lane],
        };
        for powers in [true, false] {
            let (base, random, both) = zk_kernel_ranks(kappa, 32, powers, Some(&claims), &mut rng);
            assert_eq!(base, 2 * 32 + 11, "kappa {kappa}, keys at {key_lane}");
            assert_eq!(
                random,
                crate::zk_checks::ZK_KERNEL_RANK,
                "kappa {kappa}, keys at {key_lane}"
            );
            assert_eq!(both, random, "kappa {kappa}, keys at {key_lane}");
        }
    }
}

/// The whole level-0 view leaks nothing at layouts the lane map gives (data lanes moved around the uniform ones, the
/// key block in a run of its own, up to the upper half and to the last free lanes), with claims of random weight and
/// claims shaped as a proof's ([`ClaimBlocks`]), three and nine of them (the independent review's).
#[test]
fn the_zk_opening_reveals_nothing_at_lane_mapped_layouts() {
    let mut rng = StdRng::seed_from_u64(0xBEEF);
    let uniform_lanes = verifier::zk::UNIFORM_LANES;
    let free: Vec<usize> = (0..LANES).filter(|l| !uniform_lanes.contains(l)).collect();
    // (data lanes, key lanes)
    let layouts: Vec<(Vec<usize>, Vec<usize>)> = vec![
        ((16..48).chain(8..16).chain([4, 6, 7]).collect(), vec![5]),
        ((16..48).collect(), vec![4, 5, 6, 7]),
        ((8..48).collect(), vec![48, 49]),
        (vec![62], vec![61]),
        (vec![4], vec![5]),
        (free[..54].to_vec(), free[54..].to_vec()),
        ((16..32).collect(), (32..40).collect()),
        (vec![48, 49, 50, 52, 53, 54], vec![56, 57]),
    ];
    for kappa in [4usize, 5] {
        for (data, keys) in &layouts {
            let mut roles = [Role::Zero; LANES];
            for &lane in &uniform_lanes {
                roles[lane] = Role::Random;
            }
            for &lane in data.iter().chain(keys) {
                roles[lane] = Role::Data;
            }
            for shaped in [false, true] {
                for n in [3usize, 9] {
                    let blocks: Vec<Vec<usize>> = (0..n)
                        .map(|i| {
                            let k = (i * 5) % data.len();
                            data[k..(k + 1 + i % 3).min(data.len())].to_vec()
                        })
                        .collect();
                    let mut model = clear_model(kappa, roles, uniform(), None);
                    model.data_claims = n;
                    model.claim_blocks = shaped.then(|| ClaimBlocks {
                        blocks,
                        keys: keys.clone(),
                    });
                    assert_eq!(
                        model.leak(&mut rng),
                        0,
                        "kappa {kappa}, {} data lanes, keys {keys:?}, shaped {shaped}, {n} claims",
                        data.len()
                    );
                }
            }
        }
    }
}

/// Lemma K'1's and K'2's base cases (`doc/zk-mode.md`, section 3.7), from which an induction on the degree gives
/// every size: the paddings' words below coefficient 2 on the 64 lanes fold onto all of the 15-word target (degree 7,
/// the top coefficient in `K prod beta`), and the uniform lanes' words below coefficient 3 onto the 17-word one. Each
/// is the non-vanishing of a fixed minor, whatever `kappa`; with only the group, or the group and one late lane, the
/// uniform lanes fall short.
#[test]
fn the_zk_stacks_base_cases_hold() {
    let mut rng = StdRng::seed_from_u64(0xBA5E);
    for _ in 0..20 {
        let challenges: Vec<FoldChallenges> = (0..INITIAL_FOLDING_FACTOR)
            .map(|_| FoldChallenges {
                alpha: F128::from_limbs([rng.random(), rng.random()]),
                beta: F128::from_limbs([rng.random(), rng.random()]),
            })
            .collect();
        let all: Vec<usize> = (0..LANES).collect();
        assert_eq!(rank(folded_columns(&all, 2, &challenges)), 15);
        assert_eq!(rank(folded_columns(&verifier::zk::UNIFORM_LANES, 3, &challenges)), 17);
        assert!(rank(folded_columns(&[0, 1, 2, 3, 63], 3, &challenges)) < 17);
    }
}

/// The prover's hiding check (`crate::zk_checks`) passes at random challenges, at real sizes, and fails where its
/// lemma does: a round whose root lies in `K`.
#[test]
fn the_hiding_checks_pass_at_random_challenges() {
    use crate::zk_checks::{ZK_CHECK_WEIGHT_COEFFICIENTS, eq_at, zk_opening_ok};
    let mut rng = StdRng::seed_from_u64(0xC4EC);
    let mut e = || F128::from_limbs([rng.random(), rng.random()]);
    for kappa in [10usize, 12] {
        let mut challenges: Vec<FoldChallenges> = (0..INITIAL_FOLDING_FACTOR)
            .map(|_| FoldChallenges { alpha: e(), beta: e() })
            .collect();
        let z0: Vec<F128> = (0..kappa + INITIAL_FOLDING_FACTOR).map(|_| e()).collect();
        let group = crate::stack_open::GroupClaim {
            point: (0..kappa).map(|_| e()).collect(),
            scales: (0..verifier::zk::UNIFORM_LANES.len()).map(|_| e()).collect(),
        };
        // The batched weight as the opening builds it: the claims' on the data lanes, the OOD and group claims'.
        let (l_ood, l_group) = (e(), e());
        let weight: Vec<F128> = (0..ZK_CHECK_WEIGHT_COEFFICIENTS * LANES)
            .map(|j| {
                let (c, u) = (j / LANES, j % LANES);
                let index = (u << kappa) + c;
                let uniform = verifier::zk::UNIFORM_LANES.iter().position(|&l| l == u);
                let (claims, group) = match uniform {
                    Some(j) => (F128::ZERO, l_group * group.scales[j] * eq_at(&group.point, c)),
                    None => (e(), F128::ZERO),
                };
                claims + l_ood * eq_at(&z0, index) + group
            })
            .collect();
        assert!(zk_opening_ok(&challenges, kappa, &weight, &z0, &group), "kappa {kappa}");
        // Round 4's root in `K`: `alpha_4 = beta_4 k`.
        challenges[3].alpha = challenges[3].beta.mul_base(F64(7));
        assert!(!zk_opening_ok(&challenges, kappa, &weight, &z0, &group));
    }
}

/// The checks' serial level 0 is the opening's: the same tables and folded lane as [`Dense`] on a random vector.
#[test]
fn level0_matches_dense() {
    let mut rng = StdRng::seed_from_u64(0x1E0);
    let mut e = || F128::from_limbs([rng.random(), rng.random()]);
    let challenges: Vec<FoldChallenges> = (0..INITIAL_FOLDING_FACTOR)
        .map(|_| FoldChallenges { alpha: e(), beta: e() })
        .collect();
    let f: Vec<F128> = (0..40 * LANES).map(|_| e()).collect();
    let w: Vec<F128> = (0..40 * LANES).map(|_| e()).collect();
    assert_eq!(
        level0(f.clone(), &w, &challenges),
        crate::zk_checks::level0_dense(f, &w, &challenges)
    );
}
