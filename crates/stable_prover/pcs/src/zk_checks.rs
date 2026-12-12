//! The zk-mode prover's hiding checks (`doc/zk-mode.md`, section 4.9, "The prover rejects bad challenges"): each a
//! predicate on public values only (challenges, claim weights, layout), under which a hiding lemma of section 3.7
//! holds exactly. When one fails the opening marks its transcript rejected (`ProverState::reject`) and the caller
//! proves again from fresh randomness, at most [`MAX_ZK_ATTEMPTS`] times. Each fails with probability near `2^-50`
//! at most, so a restart is rare; the verifier never runs them.

use primitives::field::{F64, F128};

use crate::whir::FoldChallenges;
#[cfg(test)]
use crate::whir::{Dense, FoldRounds};
use verifier::INITIAL_FOLDING_FACTOR;

/// Attempts a zk-mode prover makes before it reports that its challenges kept failing the checks.
pub const MAX_ZK_ATTEMPTS: usize = 8;

const LANES: usize = 1 << INITIAL_FOLDING_FACTOR;

/// The key opening's check (Lemma K3) on the uniform lanes' kernel vectors below this coefficient.
pub(crate) const KEY_CHECK_DEGREE: usize = 32;

/// The weight's coefficients that check reads: a vector below [`KEY_CHECK_DEGREE`] reaches six more in the rounds.
pub(crate) const KEY_CHECK_WEIGHT_COEFFICIENTS: usize = KEY_CHECK_DEGREE + INITIAL_FOLDING_FACTOR + 2;

/// The key commitment's uniform lanes (`verifier::zk::zk_key_stack`).
const KEY_UNIFORM_LANES: [usize; 5] = [0, 1, 2, 3, verifier::zk::KEY_LAST_LANE];

fn in_k(x: F128) -> bool {
    x.c1 == 0
}

/// `eq(r, index)`, bit `k` of `index` against `r_k`, as `eq_table` orders it.
pub(crate) fn eq_at(r: &[F128], index: usize) -> F128 {
    (r.iter().enumerate()).fold(F128::ONE, |acc, (k, &rk)| {
        acc * if (index >> k) & 1 == 1 { rk } else { F128::ONE + rk }
    })
}

/// The rank over `K` of the rows of `m`, `K` matrices being rows of words.
pub(crate) fn rank(mut m: Vec<Vec<F64>>) -> usize {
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

/// A basis over `K` of the combinations of `columns` that vanish.
pub(crate) fn nullspace(columns: &[Vec<F64>]) -> Vec<Vec<F64>> {
    let n = columns.len();
    let width = columns.first().map_or(0, Vec::len);
    let mut rows: Vec<(Vec<F64>, Vec<F64>)> = (columns.iter().enumerate())
        .map(|(j, c)| {
            let mut e = vec![F64::ZERO; n];
            e[j] = F64::ONE;
            (c.clone(), e)
        })
        .collect();
    let mut rank = 0;
    for col in 0..width {
        let Some(pivot) = (rank..n).find(|&r| rows[r].0[col] != F64::ZERO) else {
            continue;
        };
        rows.swap(rank, pivot);
        let inv = rows[rank].0[col].inv();
        let (pv, pe) = rows[rank].clone();
        for (r, (v, e)) in rows.iter_mut().enumerate() {
            if r != rank && v[col] != F64::ZERO {
                let factor = v[col] * inv;
                for (o, &x) in v.iter_mut().zip(&pv) {
                    *o += factor * x;
                }
                for (o, &x) in e.iter_mut().zip(&pe) {
                    *o += factor * x;
                }
            }
        }
        rank += 1;
    }
    rows.split_off(rank).into_iter().map(|(_, e)| e).collect()
}

/// A lane-interleaved vector's level 0 (word `c` of lane `l` at `c * 64 + l`): the six rounds' tables under `w`, then
/// the folded lane. The checks' vectors are short, so this runs on the calling thread; it is [`Dense`]'s arithmetic
/// (`level0_matches_dense`).
pub(crate) fn level0(mut f: Vec<F128>, w: &[F128], challenges: &[FoldChallenges]) -> (Vec<F128>, Vec<F128>) {
    let mut w = w.to_vec();
    let mut stride = LANES;
    let mut tables = Vec::with_capacity(4 * challenges.len());
    for ch in challenges {
        let half = stride / 2;
        let xf = |f: &[F128], q: usize| {
            let (c, m) = (q / half, q % half);
            crate::xmul::x_coef(|i| f.get(i * stride + 2 * m).copied().unwrap_or(F128::ZERO), c)
        };
        let mut acc = [F128::ZERO; 4];
        for q in 0..w.len() / 2 {
            let (fq, gq) = (f[2 * q], f[2 * q + 1]);
            let (w0, w1) = (w[2 * q], w[2 * q + 1]);
            let x = xf(&f, q);
            acc[0] += w0 * gq;
            acc[1] += (w0 + w1) * fq;
            acc[2] += w0 * x;
            acc[3] += w1 * x;
        }
        tables.extend(acc);
        let pairs = (f.len() / stride + 1) * half;
        let folded: Vec<F128> = (0..pairs)
            .map(|q| {
                let at = |i: usize| f.get(i).copied().unwrap_or(F128::ZERO);
                ch.alpha * at(2 * q) + ch.beta * xf(&f, q) + at(2 * q + 1)
            })
            .collect();
        f = folded;
        w = (0..w.len() / 2)
            .map(|q| w[2 * q] + ch.alpha * (w[2 * q] + w[2 * q + 1]))
            .collect();
        stride = half;
    }
    (tables, f)
}

/// [`level0`] by [`Dense`], the opening's own rounds.
#[cfg(test)]
pub(crate) fn level0_dense(f: Vec<F128>, w: &[F128], challenges: &[FoldChallenges]) -> (Vec<F128>, Vec<F128>) {
    let mut dense = Dense {
        f,
        w: w.to_vec(),
        stride: LANES,
    };
    let mut tables = Vec::new();
    for ch in challenges {
        tables.extend(dense.table());
        dense.fold(ch);
    }
    (tables, dense.f)
}

fn limbs(v: &[F128]) -> Vec<F64> {
    v.iter().flat_map(|v| v.to_limbs().map(F64)).collect()
}

/// The folded lane of each word `(u, c)` of `lanes`, `c < t`, by itself, as `K` words.
pub(crate) fn folded_columns(lanes: &[usize], t: usize, challenges: &[FoldChallenges]) -> Vec<Vec<F64>> {
    let mut columns = Vec::new();
    for &u in lanes {
        for c in 0..t {
            let mut f = vec![F128::ZERO; t * LANES];
            f[c * LANES + u] = F128::ONE;
            columns.push(limbs(&level0(f, &[], challenges).1));
        }
    }
    columns
}

/// Lemma L (i) and the roots in Lemmas K1 and K3: every round's factor `alpha_k + beta_k X` has its root
/// `alpha_k / beta_k` outside `K`, so outside every domain and `alpha_k != 0`.
pub(crate) fn fold_roots_outside_k(challenges: &[FoldChallenges]) -> bool {
    (challenges.iter()).all(|ch| ch.beta != F128::ZERO && !in_k(ch.alpha * ch.beta.inv()))
}

/// Lemma L (ii): the `y`-part of round 1's factor, `Im(alpha_1) + Im(beta_1) X`, is nonzero with no root in
/// `V_kappa = {0, ..., 2^kappa - 1}`, so it is a unit modulo `What_kappa`.
pub(crate) fn low_part_onto(challenges: &[FoldChallenges], kappa: usize) -> bool {
    let (a, b) = (F64(challenges[0].alpha.c1), F64(challenges[0].beta.c1));
    if b == F64::ZERO {
        a != F64::ZERO
    } else {
        (a * b.inv()).0 >> kappa != 0
    }
}

/// Lemma L's OOD term: a nonzero `s` of degree below 4 on the random group `group..group + 4` with a zero folded
/// lane, and its copy `What_2 s` (moved up by 4), have OOD answers `A` and `r_2 A`; the check is `A != 0` and
/// `r_2` outside `K`, so the OOD answer has `K`-rank 2 on the kernel.
pub(crate) fn stack_ood_masked(challenges: &[FoldChallenges], kappa: usize, group: usize, z0: &[F128]) -> bool {
    let lanes = [group, group + 1, group + 2, group + 3];
    let kernel = nullspace(&folded_columns(&lanes, 4, challenges));
    let Some(s) = kernel.first() else {
        return false;
    };
    let ood = |shift: usize| {
        (s.iter().enumerate())
            .map(|(n, &x)| eq_at(z0, (lanes[n / 4] << kappa) + n % 4 + shift).mul_base(x))
            .fold(F128::ZERO, |a, b| a + b)
    };
    let (a, b) = (ood(0), ood(4));
    a != F128::ZERO && !in_k(b * a.inv())
}

/// Every check of the stack's opening (Lemma L): after level 0's rounds, at the group's lane `group` and the OOD
/// point `z0`.
pub(crate) fn stack_opening_ok(challenges: &[FoldChallenges], kappa: usize, group: usize, z0: &[F128]) -> bool {
    fold_roots_outside_k(challenges)
        && low_part_onto(challenges, kappa)
        && stack_ood_masked(challenges, kappa, group, z0)
}

/// Every check of the key commitment's opening (Lemmas K1 to K3): `weight` the batched weight lane-interleaved over
/// its first [`KEY_CHECK_WEIGHT_COEFFICIENTS`] coefficients, `ood_point` the key commitment's OOD point (the whole
/// stack) and `group_point` its group claim's (lanes 0 to 3).
pub(crate) fn key_opening_ok(
    challenges: &[FoldChallenges],
    kappa: usize,
    weight: &[F128],
    ood_point: &[F128],
    group_point: &[F128],
) -> bool {
    if !fold_roots_outside_k(challenges) {
        return false;
    }
    // K1 and K2's base cases: degree below 2 onto the 9-word target, all eight lanes and the uniform five.
    let committed: Vec<usize> = (0..=verifier::zk::KEY_LAST_LANE).collect();
    if rank(folded_columns(&committed, 2, challenges)) != 9
        || rank(folded_columns(&KEY_UNIFORM_LANES, 2, challenges)) != 9
    {
        return false;
    }
    // K3: on the uniform lanes' kernel vectors below `KEY_CHECK_DEGREE`, the tables, `mu` and the OOD answer reach
    // rank 26, the most the kernel allows. Each word's folded lane and (tables, `mu`, OOD) once; the kernel vectors'
    // are their combinations.
    let t = KEY_CHECK_DEGREE;
    let len = KEY_CHECK_WEIGHT_COEFFICIENTS * LANES;
    assert_eq!(weight.len(), len, "the weight's low coefficients");
    let units: Vec<(Vec<F64>, Vec<F128>)> = parallel::map_collect(KEY_UNIFORM_LANES.len() * t, |n| {
        let (u, c) = (KEY_UNIFORM_LANES[n / t], n % t);
        let mut f = vec![F128::ZERO; len];
        f[c * LANES + u] = F128::ONE;
        let (mut shown, folded) = level0(f, weight, challenges);
        let index = (u << kappa) + c;
        shown.push(if u < 4 { eq_at(group_point, index) } else { F128::ZERO });
        shown.push(eq_at(ood_point, index));
        (limbs(&folded), shown)
    });
    let columns: Vec<Vec<F64>> = units.iter().map(|(folded, _)| folded.clone()).collect();
    let shown: Vec<Vec<F64>> = nullspace(&columns)
        .iter()
        .map(|k| {
            let mut total = vec![F128::ZERO; units[0].1.len()];
            for (&x, (_, unit)) in k.iter().zip(&units) {
                if x != F64::ZERO {
                    for (o, &v) in total.iter_mut().zip(unit) {
                        *o += v.mul_base(x);
                    }
                }
            }
            limbs(&total)
        })
        .collect();
    rank(shown) == 26
}

#[cfg(feature = "test-hooks")]
thread_local! {
    static FORCED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static REJECTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Test only (feature `test-hooks`): how many openings on this thread have failed their check, forced or not.
#[cfg(feature = "test-hooks")]
pub fn rejections() -> usize {
    REJECTED.get()
}

/// Count a failed check, for [`rejections`].
pub(crate) fn note_rejection() {
    #[cfg(feature = "test-hooks")]
    REJECTED.set(REJECTED.get() + 1);
}

/// Test only (feature `test-hooks`): the next `n` zk-mode stack openings on this thread fail their check.
#[cfg(feature = "test-hooks")]
pub fn force_rejections(n: usize) {
    FORCED.set(n);
}

/// Whether a test forces this opening's check to fail.
pub(crate) fn forced() -> bool {
    #[cfg(feature = "test-hooks")]
    {
        let n = FORCED.get();
        if n > 0 {
            FORCED.set(n - 1);
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    /// The `test-hooks` features (this crate's and the verifier's) reach only test builds: no normal or build
    /// dependency of any workspace member turns them on, only `lean_vm_core`'s and this crate's dev-dependencies. A
    /// `compile_error!` cannot guard them, since `cargo test --release` builds them in release mode; this checks the
    /// workspace's normal feature graph instead.
    #[test]
    fn test_hooks_reach_no_normal_build() {
        let manifest = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../Cargo.toml");
        let tree = |edges: &str| {
            let out = std::process::Command::new(env!("CARGO"))
                .args([
                    "tree",
                    "--offline",
                    "--workspace",
                    "--manifest-path",
                    manifest,
                    "-e",
                    edges,
                ])
                .output()
                .expect("cargo tree runs");
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            String::from_utf8(out.stdout)
                .expect("utf-8")
                .matches("\"test-hooks\"")
                .count()
        };
        assert_eq!(
            tree("normal,build,features"),
            0,
            "a normal build turns on a test-hooks feature"
        );
        assert!(
            tree("normal,dev,features") > 0,
            "the dev-dependencies do, so the search sees them"
        );
    }
}
