//! The rank model of a zk-mode level 0 under plain WHIR (`doc/zk-mode.md`, section 3.7, Lemma K'): every value level
//! 0 shows (the rounds' `h_j(0)` and `X^2` coefficients, the folded message, the group claim's value `mu`, the OOD
//! answer `y_0`, the opened rows and `padfold`) is a `K`-linear map of the secret words (data, keys) and of the uniform
//! lanes' words and the paddings, at random challenges. The leak is
//! `rank [[A_r, A_d], [0, P_c]] - rank A_r - rank P_c` `K` words, `A_r` the shown values' map on the uniform words and
//! the paddings, `A_d` on the secret words, `P_c` the public claims' on the secret words. The words the layout fixes to
//! zero are no variable.
//!
//! The model computes what it shows from a unit word directly, round by round, apart from `zk_checks`'s
//! `ShownMap`, and the tests compare its verdict with the predicate's (`zk_checks::kernel_hides`).

use super::tests::{novel_x, rank};
use super::*;
use crate::zk_checks::{self, KernelCheck, Level0View, ShownMap, SparseClaim, limbs};
use primitives::multilinear::eq_table_serial;
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::Subspace;
use verifier::zk::UNIFORM_LANES;

const LANES: usize = 1 << INITIAL_FOLDING_FACTOR;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Role {
    Data,
    Random,
    Zero,
}

/// The public claims on the data: `Random(n)`, `n` claims of random weights on every data word; or shaped as a
/// proof's: per block of lanes, an `eq` on a lane's variables times a scalar per lane, and random weights on the key
/// lanes (the key parts).
#[derive(Clone, Debug)]
enum Claims {
    Random(usize),
    Shaped { blocks: Vec<Vec<usize>>, keys: Vec<usize> },
}

#[derive(Clone, Debug)]
struct Model {
    kappa: usize,
    roles: [Role; LANES],
    claims: Claims,
    /// The lanes the group claim weights, each with its own point or one shared point.
    group: Vec<usize>,
    per_lane: bool,
    /// The opened rows and the paddings' length.
    rows: usize,
    npad: usize,
    log_inv_rate: usize,
}

struct Out {
    leak: usize,
    /// `dim T(V_U)`: the rank of (tables, `mu`, `y_0`) on the uniform words' kernel of the fold.
    kernel_rank: usize,
    /// The predicate's verdict at the same challenges, when the layout's uniform lanes are `UNIFORM_LANES`.
    predicate: Option<KernelCheck>,
}

fn e_limbs(v: F192) -> Vec<F64> {
    limbs(v).to_vec()
}

impl Model {
    fn run(&self, rng: &mut StdRng) -> Out {
        let kappa = self.kappa;
        let lane = 1usize << kappa;
        let words = lane * LANES;
        let m = kappa + INITIAL_FOLDING_FACTOR;
        let mut e = || -> F192 { rng.random() };
        // Word `i = u 2^kappa + c`: lane `u`, word `c`; the fold binds the lane bits first, bit 0 first.
        let z0: Vec<F192> = (0..m).map(|_| e()).collect();
        let eq_z0 = eq_table_serial(&z0);
        let data = |i: usize| self.roles[i / lane] == Role::Data;
        let claims: Vec<Vec<F192>> = match &self.claims {
            Claims::Random(n) => (0..*n)
                .map(|_| (0..words).map(|i| if data(i) { e() } else { F192::ZERO }).collect())
                .collect(),
            Claims::Shaped { blocks, keys } => blocks
                .iter()
                .map(|block| {
                    let eq = eq_table_serial(&(0..kappa).map(|_| e()).collect::<Vec<_>>());
                    let scale: Vec<F192> = (0..LANES).map(|_| e()).collect();
                    (0..words)
                        .map(|i| {
                            let l = i / lane;
                            if block.contains(&l) {
                                scale[l] * eq[i % lane]
                            } else if keys.contains(&l) {
                                e()
                            } else {
                                F192::ZERO
                            }
                        })
                        .collect()
                })
                .collect(),
        };
        let shared = eq_table_serial(&(0..kappa).map(|_| e()).collect::<Vec<_>>());
        let group_lanes: Vec<Vec<F192>> = self
            .group
            .iter()
            .map(|_| {
                let scale = e();
                let eq = if self.per_lane {
                    eq_table_serial(&(0..kappa).map(|_| e()).collect::<Vec<_>>())
                } else {
                    shared.clone()
                };
                eq.into_iter().map(|w| scale * w).collect()
            })
            .collect();
        let group = |i: usize| -> F192 {
            match self.group.iter().position(|&g| g == i / lane) {
                Some(k) => group_lanes[k][i % lane],
                None => F192::ZERO,
            }
        };
        let lambdas: Vec<F192> = (0..claims.len() + 2).map(|_| e()).collect();
        let weight: Vec<F192> = (0..words)
            .map(|i| {
                let w = lambdas[0] * eq_z0[i] + lambdas[1] * group(i);
                claims.iter().zip(&lambdas[2..]).fold(w, |w, (c, &l)| w + l * c[i])
            })
            .collect();
        let fc: Vec<F192> = (0..INITIAL_FOLDING_FACTOR).map(|_| e()).collect();
        let lane_eq: Vec<F192> = (0..LANES)
            .map(|u| {
                (0..INITIAL_FOLDING_FACTOR).fold(F192::ONE, |a, j| {
                    a * if u >> j & 1 == 1 { fc[j] } else { F192::ONE + fc[j] }
                })
            })
            .collect();
        // The opened rows, at distinct points of the domain, and the padding multiplier there.
        let log_domain = kappa + self.log_inv_rate;
        let mut points = Vec::new();
        while points.len() < self.rows {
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
        let shift = Subspace::new(kappa).at(verifier::K(1 << log_domain));
        let mult: Vec<F64> = points
            .iter()
            .map(|&x| F64(verifier::zk_padding_factor(&Subspace::new(kappa).at(verifier::K(x as u64)), &shift).0))
            .collect();
        // The weight after each round, lane-major.
        let mut folded = vec![weight];
        for &r in &fc {
            let w = &folded[folded.len() - 1];
            let next: Vec<F192> = (0..w.len() / 2)
                .map(|i| {
                    let (l, c) = (i / lane, i % lane);
                    let (a, b) = (w[2 * l * lane + c], w[(2 * l + 1) * lane + c]);
                    a + r * (a + b)
                })
                .collect();
            folded.push(next);
        }
        // A unit word's shown values: (everything level 0 shows, the folded message, tables mu y_0).
        let word = |i: usize| -> (Vec<F64>, Vec<F64>, Vec<F64>) {
            let (u, c) = (i / lane, i % lane);
            let mut kernel = Vec::new();
            // The unit's lane and value after each round.
            let (mut l, mut val) = (u, F192::ONE);
            for (j, w) in folded[..INITIAL_FOLDING_FACTOR].iter().enumerate() {
                let pair = l / 2;
                let (w0, w1) = (w[2 * pair * lane + c], w[(2 * pair + 1) * lane + c]);
                let (f0, f1) = if l % 2 == 0 {
                    (val, F192::ZERO)
                } else {
                    (F192::ZERO, val)
                };
                kernel.extend(e_limbs(w0 * f0));
                kernel.extend(e_limbs((w0 + w1) * (f0 + f1)));
                val = f0 + fc[j] * (f0 + f1);
                l = pair;
            }
            kernel.extend(e_limbs(group(i)));
            kernel.extend(e_limbs(eq_z0[i]));
            let mut message = vec![F64::ZERO; 3 * lane];
            message[3 * c..3 * c + 3].copy_from_slice(&limbs(val));
            let mut shown = [kernel.clone(), message.clone()].concat();
            for w in &what {
                shown.extend((0..LANES).map(|k| if k == u { novel_x(c, w) } else { F64::ZERO }));
            }
            shown.extend(vec![F64::ZERO; 3 * self.npad]);
            (shown, message, kernel)
        };
        let padding = |l: usize, j: usize| -> Vec<F64> {
            let mut shown = vec![F64::ZERO; zk_checks::SHOWN + 3 * lane];
            for (w, &mm) in what.iter().zip(&mult) {
                shown.extend((0..LANES).map(|k| if k == l { mm * novel_x(j, w) } else { F64::ZERO }));
            }
            let mut padfold = vec![F64::ZERO; 3 * self.npad];
            padfold[3 * j..3 * j + 3].copy_from_slice(&limbs(lane_eq[l]));
            [shown, padfold].concat()
        };
        let width = 3 * claims.len();
        let (mut random, mut secret, mut public, mut message, mut kernel) = (vec![], vec![], vec![], vec![], vec![]);
        for i in 0..words {
            let p: Vec<F64> = claims.iter().flat_map(|c| limbs(c[i])).collect();
            match self.roles[i / lane] {
                Role::Data => {
                    let (shown, _, _) = word(i);
                    public.push(p.clone());
                    secret.push([shown, p].concat());
                }
                Role::Random => {
                    let (shown, f1, t) = word(i);
                    random.push([shown, vec![F64::ZERO; width]].concat());
                    kernel.push([f1.clone(), t].concat());
                    message.push(f1);
                }
                Role::Zero => {}
            }
        }
        for l in 0..LANES {
            for j in 0..self.npad {
                random.push([padding(l, j), vec![F64::ZERO; width]].concat());
            }
        }
        let random_rank = rank(random.clone());
        let leak = rank(random.into_iter().chain(secret).collect()) - random_rank - rank(public);
        let kernel_rank = rank(kernel) - rank(message);
        let predicate = (self.roles.iter().enumerate())
            .all(|(l, &r)| (r == Role::Random) == UNIFORM_LANES.contains(&l))
            .then_some(())
            .filter(|_| self.group == UNIFORM_LANES)
            .map(|()| {
                let shown = ShownMap::new(&folded[0], group_lanes.clone(), &z0, &fc);
                let sparse: Vec<SparseClaim> = claims
                    .iter()
                    .map(|c| SparseClaim {
                        segments: vec![(0, c.clone())],
                    })
                    .collect();
                let secret: Vec<(usize, usize)> = (0..LANES)
                    .filter(|&l| self.roles[l] == Role::Data)
                    .map(|l| (l * lane, lane))
                    .collect();
                zk_checks::kernel_hides(&Level0View {
                    shown: &shown,
                    claims: &sparse,
                    secret: &secret,
                    fc: &fc,
                })
            });
        Out {
            leak,
            kernel_rank,
            predicate,
        }
    }
}

/// The zk layout at `d` data lanes: the uniform lanes, then the data in the lowest free lanes.
fn roles(uniform: &[usize], d: usize) -> [Role; LANES] {
    let mut roles = [Role::Zero; LANES];
    for &l in uniform {
        roles[l] = Role::Random;
    }
    let free: Vec<usize> = (0..LANES).filter(|&l| roles[l] == Role::Zero).take(d).collect();
    for l in free {
        roles[l] = Role::Data;
    }
    roles
}

fn model(kappa: usize, uniform: &[usize], d: usize) -> Model {
    Model {
        kappa,
        roles: roles(uniform, d),
        claims: Claims::Random(3),
        group: uniform.to_vec(),
        per_lane: true,
        rows: 6,
        npad: 8,
        log_inv_rate: 1,
    }
}

/// No leak at any data lane count, at `kappa = 4` and at a few counts at 5, with the group claim's point per uniform
/// lane; and wherever the predicate holds the model finds no leak, and it holds at every count.
#[test]
fn the_zk_opening_reveals_nothing_past_its_claims() {
    let mut rng = StdRng::seed_from_u64(0x2E40);
    let counts = (1..=56).map(|d| (4, d)).chain([(5, 1), (5, 4), (5, 13), (5, 40)]);
    for (kappa, d) in counts {
        let out = model(kappa, &UNIFORM_LANES, d).run(&mut rng);
        assert_eq!(out.leak, 0, "kappa {kappa}, {d} data lanes");
        let predicate = out.predicate.expect("the zk layout");
        assert!(predicate.holds(), "kappa {kappa}, {d} data lanes: {predicate:?}");
        assert_eq!(
            matches!(predicate, KernelCheck::Full { .. }),
            out.kernel_rank == zk_checks::SHOWN_ON_KERNEL,
            "kappa {kappa}, {d}: the fast path is dim T(V_U) = 39"
        );
    }
}

/// Claims shaped as a proof's, nine of them, at lane-mapped layouts: an `eq` on two lanes of the data, random weights
/// on a key lane.
#[test]
fn the_zk_opening_reveals_nothing_at_proof_shaped_claims() {
    let mut rng = StdRng::seed_from_u64(0x5A9E);
    for (kappa, d) in [(4usize, 3usize), (4, 10), (4, 39), (5, 20), (4, 56)] {
        let roles = roles(&UNIFORM_LANES, d);
        let data: Vec<usize> = (0..LANES).filter(|&l| roles[l] == Role::Data).collect();
        let keys = vec![data[data.len() - 1]];
        let blocks = (0..9)
            .map(|k| {
                let s = (k * 3) % data.len();
                data[s..(s + 2).min(data.len())].to_vec()
            })
            .collect();
        let out = Model {
            claims: Claims::Shaped { blocks, keys },
            ..model(kappa, &UNIFORM_LANES, d)
        }
        .run(&mut rng);
        assert_eq!(out.leak, 0, "kappa {kappa}, {d} data lanes");
        assert!(out.predicate.unwrap().holds(), "kappa {kappa}, {d} data lanes");
    }
}

/// What must leak: one shared group point with at most four data lanes (3 words, and the predicate refuses it), no
/// group claim (12), uniform lanes 0 to 3 alone (18), three uniform lanes (33 or 39), fewer paddings than rows.
#[test]
fn the_controls_leak() {
    let mut rng = StdRng::seed_from_u64(0xC0A7);
    for d in 1..=4 {
        let out = Model {
            per_lane: false,
            ..model(4, &UNIFORM_LANES, d)
        }
        .run(&mut rng);
        assert_eq!(out.leak, 3, "one shared point, {d} data lanes");
        assert!(
            matches!(out.predicate, Some(KernelCheck::Larger { .. })),
            "{d}: {:?}",
            out.predicate
        );
    }
    let no_group = Model {
        group: Vec::new(),
        ..model(4, &UNIFORM_LANES, 20)
    };
    assert_eq!(no_group.run(&mut rng).leak, 12, "no group claim");
    assert_eq!(model(4, &[0, 1, 2, 3], 20).run(&mut rng).leak, 18, "lanes 0 to 3");
    assert_eq!(model(4, &[0, 1, 2], 20).run(&mut rng).leak, 33, "lanes 0 to 2");
    assert_eq!(model(4, &[0, 21, 42], 20).run(&mut rng).leak, 39, "lanes 0, 21, 42");
    let short = Model {
        rows: 8,
        npad: 7,
        ..model(4, &UNIFORM_LANES, 30)
    };
    assert!(short.run(&mut rng).leak > 0, "npad = q - 1");
    let enough = Model {
        rows: 8,
        npad: 8,
        ..model(4, &UNIFORM_LANES, 30)
    };
    assert_eq!(enough.run(&mut rng).leak, 0, "npad = q");
}

/// One shape of the zk layout with claims shaped as a proof's, and the predicate's verdict on it at random
/// challenges: blocks of `2^log` plain words (`block_logs`, largest first from 0), `key_words` key words, a point
/// claim per block, `rings` ring-switched claims (`Phi(eq)`) on the first block, each claim with a key part on an
/// entry of its own, and the row and mask claims on the keys.
struct Shape {
    block_logs: Vec<usize>,
    plain_log: usize,
    key_words: usize,
    rings: usize,
    rate: usize,
}

impl Shape {
    /// The verdict, the stack's log size, the public claims' count and the predicate's time (the shown map and K'3).
    fn check(&self, rng: &mut StdRng) -> (KernelCheck, usize, usize, f64) {
        let mut logs = self.block_logs.clone();
        logs.sort_unstable_by(|a, b| b.cmp(a));
        let stack = verifier::zk::zk_stack(&logs, self.plain_log, self.key_words, self.rate).expect("a zk stack fits");
        let n = 1usize << stack.stack_log;
        let offsets: Vec<usize> = logs
            .iter()
            .scan(0usize, |at, &log| {
                *at += 1 << log;
                Some(*at - (1 << log))
            })
            .collect();
        let data_words: usize = logs.iter().map(|&log| 1usize << log).sum();
        let at = |offset: usize| stack.physical(offset as u64) as usize;
        let entries = self.key_words / 3;
        let mut claims: Vec<Vec<F192>> = Vec::new();
        let mut next_entry = 0;
        let mut own_entry = || {
            next_entry = (next_entry + 1) % entries.max(1);
            [3 * next_entry, 3 * next_entry + 1, 3 * next_entry + 2]
        };
        let mut rng2 = StdRng::seed_from_u64(rng.random());
        let mut f = || -> F192 { rng2.random() };
        for (&offset, &log) in offsets.iter().zip(&logs) {
            let mut w = vec![F192::ZERO; n];
            let eq = eq_table_serial(&(0..log).map(|_| f()).collect::<Vec<_>>());
            w[at(offset)..][..eq.len()].copy_from_slice(&eq);
            for k in own_entry() {
                w[stack.keys_offset + k] = f();
            }
            claims.push(w);
        }
        for _ in 0..self.rings {
            let log = logs[0];
            let ring = crate::ring_switch::RingWeight {
                phi: std::array::from_fn(|_| f()),
                point: (0..log).map(|_| f()).collect(),
            };
            let mut w = vec![F192::ZERO; n];
            for (d, &x) in w[at(0)..].iter_mut().zip(&eq_table_serial(&ring.point)) {
                *d = ring.apply(x);
            }
            for k in own_entry() {
                w[stack.keys_offset + k] = f();
            }
            claims.push(w);
        }
        // The row claim on every key word, the mask claim on a few entries.
        let mut row = vec![F192::ZERO; n];
        row[stack.keys_offset..][..self.key_words]
            .iter_mut()
            .for_each(|w| *w = f());
        claims.push(row);
        let mut mask = vec![F192::ZERO; n];
        mask[stack.keys_offset..][..self.key_words.min(30)]
            .iter_mut()
            .for_each(|w| *w = f());
        claims.push(mask);
        let kappa = stack.lane_vars();
        let z0: Vec<F192> = (0..stack.stack_log).map(|_| f()).collect();
        let group: Vec<Vec<F192>> = UNIFORM_LANES
            .iter()
            .map(|_| {
                let c = f();
                eq_table_serial(&(0..kappa).map(|_| f()).collect::<Vec<_>>())
                    .into_iter()
                    .map(|x| c * x)
                    .collect()
            })
            .collect();
        let mut weight = eq_table_serial(&z0);
        let l_ood = f();
        weight.iter_mut().for_each(|w| *w = l_ood * *w);
        for (k, &u) in UNIFORM_LANES.iter().enumerate() {
            for (w, &g) in weight[u << kappa..].iter_mut().zip(&group[k]) {
                *w += g;
            }
        }
        for c in &claims {
            let l = f();
            for (w, &x) in weight.iter_mut().zip(c) {
                *w += l * x;
            }
        }
        let fc: Vec<F192> = (0..INITIAL_FOLDING_FACTOR).map(|_| f()).collect();
        let start = std::time::Instant::now();
        let shown = ShownMap::new(&weight, group, &z0, &fc);
        let mut elapsed = start.elapsed().as_secs_f64();
        let sparse: Vec<SparseClaim> = claims
            .into_iter()
            .map(|c| SparseClaim { segments: vec![(0, c)] })
            .collect();
        let secret = zk_checks::secret_words(&stack, data_words, self.key_words);
        let start = std::time::Instant::now();
        let verdict = zk_checks::kernel_hides(&Level0View {
            shown: &shown,
            claims: &sparse,
            secret: &secret,
            fc: &fc,
        });
        elapsed += start.elapsed().as_secs_f64();
        (verdict, stack.stack_log, sparse.len(), elapsed)
    }
}

/// `d` data lanes at `kappa`: whole lanes in power-of-two blocks, and the last lane cut into sub-lane blocks.
fn lanes_of(d: usize, kappa: usize) -> Vec<usize> {
    let mut logs: Vec<usize> = (0..usize::BITS as usize)
        .filter(|b| ((d - 1) >> b) & 1 == 1)
        .map(|b| kappa + b)
        .collect();
    logs.extend([kappa - 1, kappa - 2, kappa - 3, kappa - 3]);
    logs
}

/// Completeness of K'3 over the shape space the lane map produces (review F5): whether the predicate can pass depends
/// on the shape, so every data-lane count from 1 to 56, at each key-block size, at `kappa >= 10`, with claims shaped
/// as a proof's (a point claim per block, sub-lane blocks, the ring switch's `Phi(eq)`, key parts, the row and mask
/// claims), must pass at random challenges. A failure names its shape.
#[test]
fn the_kernel_check_passes_at_every_layout_shape() {
    let mut rng = StdRng::seed_from_u64(0x5AA9E);
    let kappa = 10;
    let mut failures = Vec::new();
    for d in 1..=56 {
        for key_words in [300usize, 3 << 10, 2 << kappa, 3 << kappa] {
            let shape = Shape {
                block_logs: lanes_of(d, kappa),
                plain_log: kappa + INITIAL_FOLDING_FACTOR,
                key_words: key_words / 3 * 3,
                rings: 1,
                rate: 2,
            };
            let (verdict, log, claims, _) = shape.check(&mut rng);
            if !verdict.holds() {
                failures.push(format!(
                    "{d} data lanes, {key_words} key words, stack 2^{log}, {claims} claims: {verdict:?}"
                ));
            }
        }
    }
    assert!(failures.is_empty(), "K'3 fails at:\n{}", failures.join("\n"));
}

/// The predicate's cost at TzEL's sizes, `2^18` to `2^20`, on the fast path (40 data lanes) and on the full one (8),
/// with 30 and 300 public claims.
/// `cargo test --release -p stable_pcs kernel_check_cost -- --ignored --nocapture`
#[test]
#[ignore = "manual cost measurement"]
fn kernel_check_cost() {
    let mut rng = StdRng::seed_from_u64(0xC057);
    for log_n in [18usize, 19, 20] {
        let kappa = log_n - INITIAL_FOLDING_FACTOR;
        for d in [40usize, 8] {
            for rings in [27usize, 297] {
                let mut block_logs = lanes_of(d, kappa);
                // Lift the plain stack to `log_n`.
                block_logs.sort_unstable();
                let shape = Shape {
                    block_logs,
                    plain_log: log_n,
                    key_words: 3 << 12,
                    rings,
                    rate: 1,
                };
                let (verdict, log, claims, seconds) = shape.check(&mut rng);
                println!("stack 2^{log}, {d} data lanes, {claims} claims: {verdict:?} in {seconds:.3} s");
            }
        }
    }
}
