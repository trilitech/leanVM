//! A zk-mode proof's prover side past the stage-1 commitment (`doc/zk-mode.md`, stages 2 and 3): the keys, which the
//! zk stack commits with the data, and after the hidden section the auxiliary values, the outer Spartan, and the
//! key vector's share of the stack's one opening.

use primitives::field::{F64, F192};
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use verifier::zk::ZkRandomness;
use verifier::zk::outer::{DUMMIES, KeyShape, opening_keys, prover_record};
use verifier::zk::record::{Keys, Recorder, Sym};
use verifier::zk::spartan::{MaskClaim, RowClaim, log_rows, mask_weight};

fn to_e(value: F192) -> verifier::E {
    let [c0, c1, c2] = value.to_limbs();
    verifier::E::new(c0, c1, c2)
}

fn to_f(value: verifier::E) -> F192 {
    F192::from_limbs([value.c0, value.c1, value.c2])
}

/// One uniform `E` element: three words, the low one first.
fn draw(rng: &mut dyn ZkRandomness) -> verifier::E {
    let c0 = rng.next_word();
    let c1 = rng.next_word();
    verifier::E::new(c0, c1, rng.next_word())
}

/// The key vector, drawn in its documented order (`doc/zk-mode.md`, "The randomness"): the dummy operands `u_1, v_1,
/// u_2, v_2` (their products follow each pair), the outer mask's coefficients, the hidden scalars' keys, then the
/// auxiliary values'.
pub(crate) struct KeyVector {
    pub(crate) shape: KeyShape,
    pub(crate) keys: Keys,
    pub(crate) mask: Vec<verifier::E>,
}

impl KeyVector {
    pub(crate) fn draw(shape: KeyShape, rng: &mut dyn ZkRandomness) -> Self {
        let mut dummies = Vec::with_capacity(DUMMIES);
        for _ in 0..2 {
            let (u, v) = (draw(rng), draw(rng));
            dummies.extend([u, v, u * v]);
        }
        let mask = (0..shape.mask_len()).map(|_| draw(rng)).collect();
        let hidden = (0..shape.hidden).map(|_| draw(rng)).collect();
        let aux = (0..shape.aux).map(|_| draw(rng)).collect();
        Self {
            shape,
            keys: Keys { dummies, hidden, aux },
            mask,
        }
    }

    /// The pads, in the order the scalars take them: the hidden scalars', then the auxiliary values'.
    pub(crate) fn pads(&self) -> Vec<F192> {
        self.keys
            .hidden
            .iter()
            .chain(&self.keys.aux)
            .map(|&k| to_f(k))
            .collect()
    }

    /// The committed words: each entry's three words, low first, entries in order.
    pub(crate) fn words(&self) -> Vec<F64> {
        let entries = self
            .keys
            .dummies
            .iter()
            .chain(&self.mask)
            .chain(&self.keys.hidden)
            .chain(&self.keys.aux);
        entries.flat_map(|e| [F64(e.c0), F64(e.c1), F64(e.c2)]).collect()
    }
}

/// Bind a table's lowest variable to `r`.
fn fold_low(table: &mut Vec<F192>, r: F192) {
    let half = table.len() / 2;
    for k in 0..half {
        table[k] = table[2 * k] + r * (table[2 * k] + table[2 * k + 1]);
    }
    table.truncate(half);
}

/// The outer Spartan's prover (`verifier::zk::spartan`): the rows' sides `[A z, B z, C z]`, which satisfy
/// `a b = c` row by row, and the mask. Returns the sumcheck's point and `gamma`.
pub(crate) fn prove_spartan(ps: &mut ProverState, sides: [Vec<F192>; 3], mask: &[F192]) -> (Vec<F192>, F192) {
    let n_rows = sides[0].len();
    let l = log_rows(n_rows);
    assert_eq!(mask.len(), 1 + 2 * l, "a mask of the system's size");
    let [mut az, mut bz, mut cz] = sides.map(|mut side| {
        side.resize(1 << l, F192::ZERO);
        side
    });
    let (g_c, g) = (mask[0], mask[1..].as_chunks::<2>().0);
    let tau = ps.sample_vec(l);
    // sum_j tau_j (g_j0 + g_j1): the mask's share of the variables still free.
    let mut suffix = tau
        .iter()
        .zip(g)
        .fold(F192::ZERO, |acc, (&t, &[g0, g1])| acc + t * (g0 + g1));
    ps.add_scalar(g_c + suffix);
    let alpha = ps.sample();
    // g_c + sum_{j<i} (g_j0 + g_j1 r_j) r_j: the mask's share of the variables bound.
    let mut prefix = g_c;
    let mut r = Vec::with_capacity(l);
    for (i, &[g0, g1]) in g.iter().enumerate() {
        suffix += tau[i] * (g0 + g1);
        let eq = eq_table(&tau[i + 1..]);
        let mut coeffs = [F192::ZERO; 3];
        for (k, &e) in eq.iter().enumerate() {
            let (a, b, c) = (
                [az[2 * k], az[2 * k + 1]],
                [bz[2 * k], bz[2 * k + 1]],
                [cz[2 * k], cz[2 * k + 1]],
            );
            // The pair's line in the variable, A B + C at X: constant, linear and square coefficients.
            let (da, db) = (a[0] + a[1], b[0] + b[1]);
            coeffs[0] += e * (a[0] * b[0] + c[0]);
            coeffs[1] += e * (a[0] * db + da * b[0] + c[0] + c[1]);
            coeffs[2] += e * da * db;
        }
        coeffs[0] += alpha * (prefix + suffix);
        coeffs[1] += alpha * g0;
        coeffs[2] += alpha * g1;
        ps.add_round_poly(&coeffs, true);
        let ri = ps.sample();
        prefix += (g0 + g1 * ri) * ri;
        for table in [&mut az, &mut bz, &mut cz] {
            fold_low(table, ri);
        }
        r.push(ri);
    }
    ps.add_scalars(&[az[0], bz[0], cz[0]]);
    let gamma = ps.sample();
    if !spartan_challenges_ok(alpha, &r, n_rows) {
        ps.reject();
    }
    (r, gamma)
}

/// Lemma S's check (`doc/zk-mode.md`, section 4.9): `alpha != 0`, so the round coefficients carry the mask, and the
/// two dummy rows, the last of the `n_rows`, have nonzero and distinct weights `eq(r, row)` in the final
/// evaluations, so that `c` is a nondegenerate bilinear form in the operands `a` and `b` leave free.
pub(crate) fn spartan_challenges_ok(alpha: F192, r: &[F192], n_rows: usize) -> bool {
    let eq = |row: usize| {
        (r.iter().enumerate()).fold(F192::ONE, |acc, (k, &rk)| {
            acc * if (row >> k) & 1 == 1 { rk } else { F192::ONE + rk }
        })
    };
    let (e1, e2) = (eq(n_rows - 2), eq(n_rows - 1));
    alpha != F192::ZERO && e1 != F192::ZERO && e2 != F192::ZERO && e1 != e2
}

/// The key vector's entry weights as word weights: entry `e`'s value is `w_0 + y w_1 + y^2 w_2`.
fn word_weights(entries: &[verifier::E]) -> Vec<F192> {
    let (y, y2) = (verifier::E::new(0, 1, 0), verifier::E::new(0, 0, 1));
    entries
        .iter()
        .flat_map(|&w| [to_f(w), to_f(w * y), to_f(w * y2)])
        .collect()
}

/// What the outer proof leaves the opening: the record, the stack's claims' values, and the key vector's two claims.
pub(crate) struct Outer {
    shape: KeyShape,
    recorder: Recorder,
    values: Vec<Sym>,
    rows: RowClaim,
    mask: MaskClaim,
}

impl Outer {
    /// The batched claim's weight on the key block's words, from the batching powers of the data claims and the two
    /// key claims (`verifier::zk::outer::opening_keys`).
    pub(crate) fn key_words(&self, scales: &[F192]) -> Vec<F192> {
        let scales: Vec<verifier::E> = scales.iter().map(|&s| to_e(s)).collect();
        assert_eq!(
            scales.len(),
            self.values.len() + 2,
            "a power for each data claim and the two key claims"
        );
        let (entries, _) = opening_keys(
            &self.recorder,
            self.shape,
            &self.values,
            &scales,
            &self.rows,
            &self.mask,
        );
        word_weights(&entries)
    }
}

/// After the hidden section: the record of the proof so far, the auxiliary values under their keys, and the outer
/// Spartan. The stack's opening follows, its key claims from these.
pub(crate) fn prove_outer(
    ps: &mut ProverState,
    bytecode: &verifier::Bytecode,
    public_input: &[u8; 32],
    vector: KeyVector,
) -> Outer {
    let KeyVector { shape, keys, mask } = vector;
    let (recorder, values) =
        prover_record(bytecode, public_input, &ps.snapshot(), keys.clone()).expect("the prover's own proof walks");
    assert_eq!(
        (recorder.hidden(), recorder.n_aux(), recorder.rows().len()),
        (shape.hidden, shape.aux, shape.rows),
        "the record has the shape the dry walk counted"
    );
    ps.set_hiding(true);
    for value in recorder.aux_values() {
        ps.add_scalar(to_f(value));
    }
    ps.set_hiding(false);
    assert_eq!(ps.keys_used(), shape.hidden + shape.aux, "every key pads one scalar");

    let mut sides: [Vec<F192>; 3] = std::array::from_fn(|_| Vec::with_capacity(shape.n_rows()));
    for row in recorder.rows() {
        for (side, &value) in sides.iter_mut().zip(row) {
            side.push(to_f(recorder.evaluate(value)));
        }
    }
    for dummy_row in keys.dummies.as_chunks::<3>().0 {
        for (side, &value) in sides.iter_mut().zip(dummy_row) {
            side.push(to_f(value));
        }
    }
    let mask_f: Vec<F192> = mask.iter().map(|&m| to_f(m)).collect();
    let (r, gamma) = prove_spartan(ps, sides, &mask_f);
    let r: Vec<verifier::E> = r.into_iter().map(to_e).collect();
    let rows = RowClaim {
        point: r.clone(),
        gamma: to_e(gamma),
        value: verifier::E::ZERO,
    };
    let mask = MaskClaim {
        weight: mask_weight(&r),
        value: verifier::E::ZERO,
    };
    Outer {
        shape,
        recorder,
        values,
        rows,
        mask,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use verifier::zk::spartan;

    /// Lemma S's check fails exactly where its lemma does: `alpha = 0`, a dummy row's weight `eq(r, row)` zero (a
    /// coordinate of `r` at 0 or 1 against that row's bit), or the two weights equal.
    #[test]
    fn the_spartan_check_fails_where_lemma_s_does() {
        let r: Vec<F192> = (0..5u64)
            .map(|k| F192::from_limbs([3 + k, 11 * k + 1, 7 * k + 2]))
            .collect();
        let alpha = F192::from_limbs([5, 9, 13]);
        assert!(spartan_challenges_ok(alpha, &r, 20));
        assert!(!spartan_challenges_ok(F192::ZERO, &r, 20));
        // Row 18 has bit 1 set: `r_1 = 0` zeroes its weight; row 19 has bit 2 clear: `r_2 = 1` zeroes its.
        let mut zero = r.clone();
        zero[1] = F192::ZERO;
        assert!(!spartan_challenges_ok(alpha, &zero, 20));
        let mut one = r.clone();
        one[2] = F192::ONE;
        assert!(!spartan_challenges_ok(alpha, &one, 20));
        // With three rows the dummies are rows 1 and 2, `eq(r, 1) = r_0 (1 + r_1) ...` and `eq(r, 2) = (1 + r_0) r_1
        // ...`: equal when `r_1 = r_0`.
        let mut tie = r;
        tie[1] = tie[0];
        assert!(!spartan_challenges_ok(alpha, &tie, 3));
    }

    /// The outer Spartan's proof verifies, and its claims hold against the sides and the mask.
    #[test]
    fn spartan_claims_hold() {
        let mut state = 0x5EED_u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            F192::from_limbs([state, state.rotate_left(31), state.rotate_left(47)])
        };
        let n = 300;
        let a: Vec<F192> = (0..n).map(|_| next()).collect();
        let b: Vec<F192> = (0..n).map(|_| next()).collect();
        let c: Vec<F192> = a.iter().zip(&b).map(|(&x, &y)| x * y).collect();
        let mask: Vec<F192> = (0..1 + 2 * log_rows(n)).map(|_| next()).collect();
        let (iv, public_input) = (verifier::Digest([1; 32]), verifier::Digest([2; 32]));
        let mut ps = ProverState::new(iv.words(), public_input.words());
        let (r, gamma) = prove_spartan(&mut ps, [a.clone(), b.clone(), c.clone()], &mask);
        let proof = ps.into_proof();
        let (rows, mask_claim) = spartan::verify_alone(&proof, iv, public_input, n).unwrap();
        assert_eq!(rows.point, r.iter().map(|&x| to_e(x)).collect::<Vec<_>>());
        assert_eq!(rows.gamma, to_e(gamma));
        let eq = eq_table(&r);
        let at_r = (0..n).fold(F192::ZERO, |acc, x| {
            acc + eq[x] * (a[x] + gamma * (b[x] + gamma * c[x]))
        });
        assert_eq!(to_e(at_r), rows.value);
        let masked = mask
            .iter()
            .zip(&mask_claim.weight)
            .fold(F192::ZERO, |acc, (&m, &w)| acc + m * to_f(w));
        assert_eq!(to_e(masked), mask_claim.value);
    }
}
