//! What a zk-mode level 0 reveals of the stack, as a linear model (`doc/zk-mode.md`, "What stage 1 hides").
//!
//! Fix the challenges. Every value level 0 reveals is then a `K`-linear function of the committed words and the
//! paddings. Split those into the data words and the random ones (the random lanes and the paddings): the revealed
//! vector is `A_d d + A_r r`, `r` uniform, so its distribution depends on the data only through the class of `A_d d`
//! modulo the image of `A_r`. When some claims' values are public (the key stack's), the simulator knows `P d` too,
//! and the values hide the rest of the data exactly when `A_d d` lies in the image of `A_r` whenever `P d = 0`, that
//! is when `rank [[A_r, A_d], [0, P]] = rank A_r + rank P`. The difference is the number of `K` words of the data the
//! values reveal beyond the public claims: the leak.

use super::tests::{novel_x, rank};
use super::*;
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
    /// Whether those claims' values are public.
    pub(super) public_claims: bool,
    /// The group claim's aligned slice, `(first lane, log2 lanes)`.
    pub(super) group_claim: Option<(usize, usize)>,
    pub(super) reveal: Reveal,
    /// Coefficients of each committed lane's padding.
    pub(super) npad: usize,
}

impl Model {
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
        let claim_weights: Vec<Vec<F128>> = (0..self.data_claims)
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
            .collect();
        let group = self.group_claim.map(|(first, log)| {
            let p: Vec<F128> = (0..kappa + log).map(|_| e()).collect();
            (first * lane, eq_table(&p))
        });
        let lambdas: Vec<F128> = (0..self.data_claims + 2).map(|_| e()).collect();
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
            (out, vec![F64::ZERO; 2 * self.data_claims])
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
        let p_words = 2 * self.data_claims;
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

/// The main stack as built at this size: data lanes `0..d`, zero lanes up to the group at `4 ceil(d / 4)`.
pub(super) fn main_roles(d: usize) -> [Role; LANES] {
    let g = d.next_multiple_of(4);
    std::array::from_fn(|l| match l {
        l if l < d => Role::Data,
        l if l < g => Role::Zero,
        l if l < g + 4 => Role::Random,
        _ => Role::Absent,
    })
}

/// The key commitment's lanes (`verifier::zk::zk_key_stack`): uniform lanes 0 to 3 and 7, the key vector's `d`
/// lanes from lane 4, zero up to lane 7.
fn key_roles(d: usize) -> [Role; LANES] {
    std::array::from_fn(|l| match l {
        0..4 | verifier::zk::KEY_LAST_LANE => Role::Random,
        l if (4..4 + d).contains(&l) => Role::Data,
        l if verifier::zk::KEY_DATA_LANES.contains(&l) => Role::Zero,
        _ => Role::Absent,
    })
}

/// The stack's opening reveals at level 0 only the folded lane's low part (the next level's message, which every
/// later message is a function of), the OOD answer and the opened rows: its tables, high part and `padfold` go under
/// keys, and there is no group claim. Jointly, with the rows of every committed lane, they reveal nothing of the
/// data, at every data lane count the layout admits. Revealing the high part as well, as `3193114e28` did, leaks.
#[test]
fn the_stack_opening_reveals_nothing_of_the_data_at_level_0() {
    let mut rng = StdRng::seed_from_u64(0x5AC);
    let revealed = Reveal {
        low: true,
        ood: true,
        rows: 4,
        ..Default::default()
    };
    let model = |kappa: usize, d: usize, reveal: Reveal| Model {
        kappa,
        roles: main_roles(d),
        data_claims: 2,
        public_claims: false,
        group_claim: None,
        reveal,
        npad: 6,
    };
    for kappa in [4usize, 5] {
        for d in 1..=60 {
            assert_eq!(
                model(kappa, d, revealed).leak(&mut rng),
                0,
                "kappa {kappa}, {d} data lanes"
            );
        }
    }
    for d in [1usize, 7, 16, 33, 60] {
        assert_eq!(model(6, d, revealed).leak(&mut rng), 0, "kappa 6, {d} data lanes");
        let with_high = Reveal { high: true, ..revealed };
        assert!(
            model(6, d, with_high).leak(&mut rng) > 0,
            "the high part leaks, {d} data lanes"
        );
    }
}

/// The key commitment's opening sends every level-0 message in the clear, its claims' values public. With its
/// layout and its group claim, the tables, the folded lane (low and high), the group claim's value, the OOD answer,
/// the opened rows and `padfold`, jointly, reveal nothing of the keys past the claims' values. Without the group
/// claim the tables leak.
#[test]
fn the_key_opening_reveals_nothing_of_the_keys_past_its_claims() {
    let mut rng = StdRng::seed_from_u64(0x4E7);
    let everything = Reveal {
        tables: true,
        low: true,
        high: true,
        mu: true,
        ood: true,
        rows: 4,
        padfold: true,
    };
    let model = |kappa: usize, d: usize, group_claim: Option<(usize, usize)>| Model {
        kappa,
        roles: key_roles(d),
        data_claims: 2,
        public_claims: true,
        group_claim,
        reveal: everything,
        npad: 6,
    };
    for kappa in [4usize, 5, 6, 7] {
        for d in 1..=verifier::zk::KEY_DATA_LANES.len() {
            assert_eq!(
                model(kappa, d, Some((0, 2))).leak(&mut rng),
                0,
                "kappa {kappa}, {d} key lanes"
            );
            assert!(
                model(kappa, d, None).leak(&mut rng) > 0,
                "no group claim, kappa {kappa}, {d} key lanes"
            );
        }
    }
}

/// As `3193114e28` built it, the stack's opening revealed data: its tables, its high part and the group claim's
/// value in the clear, with the group behind the data, leak at every size.
#[test]
fn the_stack_opening_as_first_built_leaks() {
    let mut rng = StdRng::seed_from_u64(0xB17);
    for d in [4usize, 12, 60] {
        let model = Model {
            kappa: 5,
            roles: main_roles(d),
            data_claims: 2,
            public_claims: false,
            group_claim: Some((d.next_multiple_of(4), 2)),
            reveal: Reveal {
                tables: true,
                low: true,
                high: true,
                mu: true,
                ood: true,
                ..Default::default()
            },
            npad: 6,
        };
        assert!(model.leak(&mut rng) > 0, "{d} data lanes");
    }
}
