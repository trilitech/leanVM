//! The zk-mode prover's hiding checks (`doc/zk-mode.md`, section 3.7, "The predicates", and section 4.9, "The
//! prover rejects bad challenges"): each a predicate on public values only (challenges, claim weights, layout), under
//! which a hiding lemma of section 3.7 holds exactly. When one fails the opening marks its transcript rejected
//! (`ProverState::reject`) and the caller proves again from fresh randomness, at most [`MAX_ZK_ATTEMPTS`] times. The
//! verifier never runs them.
//!
//! Level 0's rounds fold lane `u` by `e_u = eq(fc, u)`, `fc` the six rounds' challenges. The predicates:
//!
//! - **K'2** (and with it K'1, the uniform lanes being among the 64): the values `e_u` of the [`UNIFORM_LANES`] span
//!   `E` over `K` ([`uniform_lanes_span_e`]);
//! - **K'3**: `dim T(V) = dim T(V_U)` ([`kernel_hides`]), `T` the `K`-coordinates of what level 0 shows besides the
//!   folded message and the rows (the rounds' 12 scalars, the group claim's value `mu`, the OOD answer `y_0`), `V`
//!   the kernel of the fold `Phi` and of the public claims `P` on the secret and uniform words (the words the layout
//!   fixes to zero are no variable), `V_U` the fold's kernel on the uniform lanes' words. It is computed exactly, on
//!   an explicit basis of `ker Phi`.

use primitives::field::{F64, F192};
use primitives::multilinear::eq_table_serial;
use verifier::INITIAL_FOLDING_FACTOR;
use verifier::zk::{UNIFORM_LANES, ZkStack};

use crate::ring_switch::RingWeight;
use crate::stack_open::{GroupClaim, RingMap, RingSwitchOpen, StackClaim};

/// Attempts a zk-mode prover makes before it reports that its challenges kept failing the checks.
pub const MAX_ZK_ATTEMPTS: usize = 8;

const LANES: usize = 1 << INITIAL_FOLDING_FACTOR;

/// The `E` values level 0 shows besides the folded message and the rows: each round's `h_j(0)` and `X^2` coefficient,
/// then `mu`, then `y_0`.
pub(crate) const SHOWN_VALUES: usize = 2 * INITIAL_FOLDING_FACTOR + 2;

/// Their `K`-coordinates, `T`'s rows.
pub(crate) const SHOWN: usize = 3 * SHOWN_VALUES;

/// `T`'s rank on the fold's kernel with the public claims zero is at most this: the claim after the last round is
/// `<W', f^(1)>`, zero there, and an `E`-linear function of the shown values (its coefficient on the last round's
/// `h(0)` is one), so they satisfy one `E` relation, three `K` ones.
pub(crate) const SHOWN_ON_KERNEL: usize = SHOWN - 3;

/// The `K`-coordinates of an `E` value, the low limb first.
pub(crate) fn limbs(v: F192) -> [F64; 3] {
    v.to_limbs().map(F64)
}

/// An incremental row-echelon basis over `K`: each row normalized at its pivot, zero at the earlier rows' pivots.
#[derive(Clone, Debug, Default)]
pub(crate) struct Echelon {
    rows: Vec<(usize, Vec<F64>)>,
}

impl Echelon {
    /// `v` less its components along the basis: zero at every pivot.
    pub(crate) fn reduce(&self, mut v: Vec<F64>) -> Vec<F64> {
        for (pivot, row) in &self.rows {
            let c = v[*pivot];
            if c != F64::ZERO {
                for (a, &b) in v.iter_mut().zip(row) {
                    *a += c * b;
                }
            }
        }
        v
    }

    /// Add `v` to the span. Returns the pivot it takes, `None` if it was in the span already.
    pub(crate) fn insert(&mut self, v: Vec<F64>) -> Option<usize> {
        let mut v = self.reduce(v);
        let pivot = v.iter().position(|&x| x != F64::ZERO)?;
        let inv = v[pivot].inv();
        for a in &mut v {
            *a *= inv;
        }
        self.rows.push((pivot, v));
        Some(pivot)
    }

    pub(crate) fn rank(&self) -> usize {
        self.rows.len()
    }

    pub(crate) fn pivots(&self) -> impl Iterator<Item = usize> + '_ {
        self.rows.iter().map(|(pivot, _)| *pivot)
    }
}

/// The rank over `K` of `vectors`.
pub(crate) fn rank(vectors: impl IntoIterator<Item = Vec<F64>>) -> usize {
    let mut basis = Echelon::default();
    for v in vectors {
        basis.insert(v);
    }
    basis.rank()
}

/// The fold weights `e_u = eq(fc, u)` of the 64 lanes, bit `j` of `u` read by round `j`'s challenge `fc_j`.
pub(crate) fn lane_weights(fc: &[F192]) -> Vec<F192> {
    assert_eq!(fc.len(), INITIAL_FOLDING_FACTOR);
    eq_table_serial(fc)
}

/// Whether `values` span `E` over `K`.
pub(crate) fn spans_e(values: impl IntoIterator<Item = F192>) -> bool {
    rank(values.into_iter().map(|v| limbs(v).to_vec())) == 3
}

/// K'1's own hypothesis: the 64 lanes' fold weights span `E` over `K`, which K'2's implies.
#[cfg(test)]
pub(crate) fn lanes_span_e(fc: &[F192]) -> bool {
    spans_e(lane_weights(fc))
}

/// K'2: the uniform lanes' fold weights span `E` over `K`.
pub(crate) fn uniform_lanes_span_e(fc: &[F192]) -> bool {
    let e = lane_weights(fc);
    spans_e(UNIFORM_LANES.iter().map(|&u| e[u]))
}

/// A public claim's weight on the committed words: segments `(first word, weights)`.
#[derive(Clone, Debug, Default)]
pub(crate) struct SparseClaim {
    pub(crate) segments: Vec<(usize, Vec<F192>)>,
}

/// What level 0 shows of one committed word, as a function of the word: [`SHOWN_VALUES`] `E` values per unit word,
/// from the batched weight folded round by round, the group claim's weight and the OOD point.
pub(crate) struct ShownMap {
    kappa: usize,
    /// The batched weight after `j` rounds, `j < 6`: lane `l`'s word `c` at `l 2^kappa + c`.
    folded: Vec<Vec<F192>>,
    /// `prod_(k < j) eq(fc_k, bit k of u)`, `j <= 6`: a unit word of lane `u` after `j` rounds.
    partial: Vec<[F192; INITIAL_FOLDING_FACTOR + 1]>,
    /// The group claim's weight on each uniform lane, in [`UNIFORM_LANES`] order.
    group: Vec<Vec<F192>>,
    /// `eq(z_0, .)` on a lane's variables, and on the lane bits.
    ood_low: Vec<F192>,
    ood_high: Vec<F192>,
}

impl ShownMap {
    /// From the batched weight `weight` (stack order, the group claim's included), the group claim's weight on each
    /// uniform lane, the OOD point and the rounds' challenges.
    pub(crate) fn new(weight: &[F192], group: Vec<Vec<F192>>, ood: &[F192], fc: &[F192]) -> Self {
        let kappa = weight.len().ilog2() as usize - INITIAL_FOLDING_FACTOR;
        let lane = 1usize << kappa;
        let mut folded = vec![weight.to_vec()];
        for &r in &fc[..INITIAL_FOLDING_FACTOR - 1] {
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
        let partial = (0..LANES)
            .map(|u| {
                let mut p = [F192::ONE; INITIAL_FOLDING_FACTOR + 1];
                for (j, &r) in fc.iter().enumerate() {
                    p[j + 1] = p[j] * if (u >> j) & 1 == 1 { r } else { F192::ONE + r };
                }
                p
            })
            .collect();
        let (ood_low, ood_high) = (eq_table_serial(&ood[..kappa]), eq_table_serial(&ood[kappa..]));
        Self {
            kappa,
            folded,
            partial,
            group,
            ood_low,
            ood_high,
        }
    }

    /// The shown values of a unit word at lane `u`, word `c`.
    pub(crate) fn unit(&self, u: usize, c: usize) -> [F192; SHOWN_VALUES] {
        let lane = 1usize << self.kappa;
        let mut t = [F192::ZERO; SHOWN_VALUES];
        for (j, w) in self.folded.iter().enumerate() {
            let (l, val) = (u >> j, self.partial[u][j]);
            let pair = l & !1;
            if l == pair {
                t[2 * j] = w[l * lane + c] * val;
            }
            t[2 * j + 1] = (w[pair * lane + c] + w[(pair + 1) * lane + c]) * val;
        }
        if let Some(k) = UNIFORM_LANES.iter().position(|&g| g == u) {
            t[2 * INITIAL_FOLDING_FACTOR] = self.group[k][c];
        }
        t[2 * INITIAL_FOLDING_FACTOR + 1] = self.ood_high[u] * self.ood_low[c];
        t
    }

    /// The `K`-coordinates of the shown values of the fold's kernel vector of lane `v`, word `c`: the unit word plus
    /// `a_(v,p)` times the pivot lanes' units at `c` ([`Kernel`]).
    pub(crate) fn kernel_column(&self, kernel: &Kernel, v: usize, c: usize) -> Vec<F64> {
        let mut t = self.unit(v, c);
        for (&p, &a) in kernel.pivots.iter().zip(&kernel.coefficients[v]) {
            if a != F64::ZERO {
                for (x, y) in t.iter_mut().zip(self.unit(p, c)) {
                    *x += y.mul_base(a);
                }
            }
        }
        t.iter().flat_map(|&v| limbs(v)).collect()
    }
}

/// A basis of the fold's kernel at each word position: three uniform pivot lanes whose fold weights span `E`, and for
/// every other lane `v` the vector `unit(v, c) + sum_p a_(v,p) unit(p, c)`, `e_v = sum_p a_(v,p) e_p`.
pub(crate) struct Kernel {
    pub(crate) pivots: [usize; 3],
    /// `a_(v,p)` per lane, zero for a pivot.
    pub(crate) coefficients: Vec<[F64; 3]>,
}

impl Kernel {
    /// `None` when the uniform lanes' weights do not span `E` (K'2 fails).
    pub(crate) fn new(fc: &[F192]) -> Option<Self> {
        let e = lane_weights(fc);
        let mut basis = Echelon::default();
        let mut pivots = Vec::with_capacity(3);
        for &u in &UNIFORM_LANES {
            if pivots.len() < 3 && basis.insert(limbs(e[u]).to_vec()).is_some() {
                pivots.push(u);
            }
        }
        let pivots: [usize; 3] = pivots.try_into().ok()?;
        // Solve `[e_p0 e_p1 e_p2] a = e_v` over `K` by elimination on the augmented 3 x 4 matrix.
        let columns = pivots.map(|p| limbs(e[p]));
        let coefficients = (0..LANES)
            .map(|v| {
                if pivots.contains(&v) {
                    return [F64::ZERO; 3];
                }
                let target = limbs(e[v]);
                let mut m: Vec<[F64; 4]> = (0..3)
                    .map(|i| [columns[0][i], columns[1][i], columns[2][i], target[i]])
                    .collect();
                for col in 0..3 {
                    let pivot = (col..3).find(|&r| m[r][col] != F64::ZERO).expect("the pivots span E");
                    m.swap(col, pivot);
                    let inv = m[col][col].inv();
                    m[col] = m[col].map(|x| x * inv);
                    for r in 0..3 {
                        if r != col && m[r][col] != F64::ZERO {
                            let f = m[r][col];
                            let row = m[col];
                            for (x, &y) in m[r].iter_mut().zip(&row) {
                                *x += f * y;
                            }
                        }
                    }
                }
                [m[0][3], m[1][3], m[2][3]]
            })
            .collect();
        Some(Self { pivots, coefficients })
    }
}

/// Everything K'3 reads, on public values only.
pub(crate) struct Level0View<'a> {
    pub(crate) shown: &'a ShownMap,
    /// The public claims (`P`), each on the secret lanes' words only.
    pub(crate) claims: &'a [SparseClaim],
    /// The secret words (data and keys), as runs `(first word, length)` in no uniform lane, in increasing order;
    /// every other non-uniform word is one the layout fixes to zero.
    pub(crate) secret: &'a [(usize, usize)],
    pub(crate) fc: &'a [F192],
}

/// How K'3's check ended, for the tests and the cost measurement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum KernelCheck {
    /// `T(V_U)` reached [`SHOWN_ON_KERNEL`] after `columns` kernel vectors, and that bounds `T(V)`: equal.
    Full { columns: usize },
    /// `T(V_U)` fell short, at `rank`, and the secret lanes' kernel adds nothing past the public claims.
    Equal { rank: usize },
    /// It does: `dim T(V) > dim T(V_U) = rank`.
    Larger { rank: usize },
    /// K'2 fails, so no kernel basis on the uniform lanes.
    NoBasis,
}

impl KernelCheck {
    pub(crate) fn holds(self) -> bool {
        matches!(self, Self::Full { .. } | Self::Equal { .. })
    }
}

/// K'3: `dim T(V) = dim T(V_U)`, exactly.
///
/// First `T(V_U)`, column by column over the uniform lanes' kernel vectors, which stops once the rank reaches
/// [`SHOWN_ON_KERNEL`]: then `T(V) ⊆ T(V_U)` by the bound. Short of it, `T(V) = T(V_U)` exactly when the secret lanes'
/// kernel vectors, `T` projected past `T(V_U)` (`g`, `d` rows), map into nothing that the public claims (`P`, `3J`
/// rows) do not already pin: `rank [P; g] = rank P` over those vectors, `V = V_U + (span of the secret kernel
/// vectors ∩ ker P)`. A column-echelon pass with pivots on `P`'s rows first finds a vector with `P` zero and `g` not
/// the moment one exists.
pub(crate) fn kernel_hides(view: &Level0View<'_>) -> KernelCheck {
    let Some(kernel) = Kernel::new(view.fc) else {
        return KernelCheck::NoBasis;
    };
    let lane = 1usize << view.shown.kappa;
    let mut uniform = Echelon::default();
    let mut columns = 0;
    for &v in UNIFORM_LANES.iter().filter(|u| !kernel.pivots.contains(u)) {
        for c in 0..lane {
            columns += 1;
            uniform.insert(view.shown.kernel_column(&kernel, v, c));
            if uniform.rank() == SHOWN_ON_KERNEL {
                return KernelCheck::Full { columns };
            }
        }
    }
    // `g`: the coordinates of `T` past `T(V_U)`'s pivots, after reducing by it.
    let free: Vec<usize> = (0..SHOWN).filter(|i| !uniform.pivots().any(|p| p == *i)).collect();
    // `P` at each secret word: (claim, weight), the claims' segments read once.
    let rows_p = 3 * view.claims.len();
    let firsts: Vec<usize> = view
        .secret
        .iter()
        .scan(0, |n, &(_, len)| {
            *n += len;
            Some(*n - len)
        })
        .collect();
    let words: usize = view.secret.iter().map(|&(_, len)| len).sum();
    let mut at: Vec<Vec<(usize, F192)>> = vec![Vec::new(); words];
    let slot = |word: usize| -> Option<usize> {
        let k = view
            .secret
            .partition_point(|&(start, _)| start <= word)
            .checked_sub(1)?;
        let (start, len) = view.secret[k];
        (word < start + len).then(|| firsts[k] + word - start)
    };
    for (i, claim) in view.claims.iter().enumerate() {
        for (start, weights) in &claim.segments {
            for (j, &w) in weights.iter().enumerate() {
                // A weight on a word the layout fixes to zero reads nothing.
                if w != F192::ZERO
                    && let Some(s) = slot(start + j)
                {
                    at[s].push((i, w));
                }
            }
        }
    }
    let mut basis = Echelon::default();
    for (&(start, len), &first) in view.secret.iter().zip(&firsts) {
        for word in start..start + len {
            let (v, c) = (word / lane, word % lane);
            debug_assert!(!UNIFORM_LANES.contains(&v));
            let mut column = vec![F64::ZERO; rows_p + free.len()];
            for &(i, w) in &at[first + word - start] {
                column[3 * i..3 * i + 3].copy_from_slice(&limbs(w));
            }
            let t = uniform.reduce(view.shown.kernel_column(&kernel, v, c));
            for (x, &f) in column[rows_p..].iter_mut().zip(&free) {
                *x = t[f];
            }
            if basis.insert(column).is_some_and(|pivot| pivot >= rows_p) {
                return KernelCheck::Larger { rank: uniform.rank() };
            }
        }
    }
    KernelCheck::Equal { rank: uniform.rank() }
}

/// The claims a zk stack's opening batches besides the group claim, each a weight on the stack's words: the
/// ring-switched claims, the point claims, the OOD claim, then the key vector's row and mask claims, whose weights
/// (and the key parts of the others') `key_words` gives from the batching powers.
pub(crate) struct ClaimWeights<'a> {
    pub(crate) ring: &'a RingSwitchOpen,
    pub(crate) map: &'a RingMap,
    /// The point claims, then the OOD claim.
    pub(crate) claims: &'a [&'a StackClaim],
    pub(crate) key_words: &'a dyn Fn(&[F192]) -> Vec<F192>,
    pub(crate) keys_offset: usize,
    pub(crate) log_n: usize,
}

impl ClaimWeights<'_> {
    /// The claims' count, the two key claims included.
    pub(crate) fn len(&self) -> usize {
        self.ring.claims.len() + self.claims.len() + 2
    }

    /// Claim `i`'s weight on the data words (none for the key claims), scaled by `scale`, added to `dense`.
    fn add_data(&self, i: usize, scale: F192, dense: &mut [F192]) {
        let rings = self.ring.claims.len();
        if i < rings {
            let point = self.ring.claims[i].suffix_point.clone();
            let weight = RingWeight::new(self.map.0.map(|w| scale * w), point);
            weight
                .fold()
                .add_chunk(0, &mut dense[self.ring.offset..][..1 << self.ring.qkeccak_vars()]);
        } else if let Some(&&StackClaim::Point {
            offset, ref low_point, ..
        }) = self.claims.get(i - rings)
        {
            let eq = eq_table_serial(low_point);
            for (d, &e) in dense[offset..][..eq.len()].iter_mut().zip(&eq) {
                *d += scale * e;
            }
        }
    }

    /// The batched weight of every claim, `scales` its powers, written out on the stack.
    pub(crate) fn batched(&self, scales: &[F192]) -> Vec<F192> {
        assert_eq!(scales.len(), self.len());
        let mut dense = vec![F192::ZERO; 1 << self.log_n];
        for (i, &scale) in scales.iter().enumerate() {
            self.add_data(i, scale, &mut dense);
        }
        let keys = (self.key_words)(scales);
        for (d, &w) in dense[self.keys_offset..][..keys.len()].iter_mut().zip(&keys) {
            *d += w;
        }
        dense
    }

    /// The public claims, `P`: every one but the OOD claim, whose value level 0 shows, each with its key part. Each
    /// is read on the stack's words and weights no uniform lane.
    pub(crate) fn public(&self) -> Vec<SparseClaim> {
        let rings = self.ring.claims.len();
        let ood = rings + self.claims.len() - 1;
        (0..self.len())
            .filter(|&i| i != ood)
            .map(|i| {
                let mut segments = Vec::new();
                if i < ood {
                    let (start, vars) = match i.checked_sub(rings) {
                        None => (self.ring.offset, self.ring.qkeccak_vars()),
                        Some(k) => {
                            let StackClaim::Point { offset, low_point, .. } = self.claims[k];
                            (*offset, low_point.len())
                        }
                    };
                    let mut dense = vec![F192::ZERO; 1 << self.log_n];
                    self.add_data(i, F192::ONE, &mut dense);
                    segments.push((start, dense[start..][..1 << vars].to_vec()));
                }
                let mut unit = vec![F192::ZERO; self.len()];
                unit[i] = F192::ONE;
                let keys = (self.key_words)(&unit);
                if keys.iter().any(|&w| w != F192::ZERO) {
                    segments.push((self.keys_offset, keys));
                }
                SparseClaim { segments }
            })
            .collect()
    }
}

/// A zk opening's state when level 0's rounds are done, for its checks.
pub(crate) struct Opening<'a> {
    pub(crate) stack: &'a ZkStack,
    pub(crate) weights: &'a ClaimWeights<'a>,
    /// The batched weight the rounds folded, the group claim's included, in stack order.
    pub(crate) weight: &'a [F192],
    /// The group claim's power of the batching challenge.
    pub(crate) group_scale: F192,
    pub(crate) group: &'a GroupClaim,
    pub(crate) ood: &'a [F192],
    /// The plain stack's words, which the lane map places, and the key vector's.
    pub(crate) data_words: usize,
    pub(crate) key_words: usize,
    pub(crate) fc: &'a [F192],
}

impl Opening<'_> {
    /// The secret words: the plain stack's, lane by lane where the lane map puts them, and the key vector's; the
    /// rest of the last data lane and of the key run is zero by the layout.
    fn secret_words(&self) -> Vec<(usize, usize)> {
        secret_words(self.stack, self.data_words, self.key_words)
    }
}

/// The secret words of a zk stack holding `data_words` plain words and `key_words` key words, as increasing runs.
pub(crate) fn secret_words(stack: &ZkStack, data_words: usize, key_words: usize) -> Vec<(usize, usize)> {
    let lane = 1usize << stack.lane_vars();
    let mut runs: Vec<(usize, usize)> = (stack.lane_map.iter().enumerate())
        .map(|(i, &to)| (to * lane, data_words.saturating_sub(i * lane).min(lane)))
        .chain([(stack.keys_offset, key_words)])
        .filter(|&(_, len)| len > 0)
        .collect();
    runs.sort_unstable();
    runs
}

/// The shown map of a zk opening whose level 0 rounds are done.
fn shown_map(opening: &Opening<'_>) -> ShownMap {
    let group: Vec<Vec<F192>> = (opening.group.points.iter().zip(&opening.group.scales))
        .map(|(point, &c)| {
            let scale = opening.group_scale * c;
            eq_table_serial(point).into_iter().map(|e| scale * e).collect()
        })
        .collect();
    ShownMap::new(opening.weight, group, opening.ood, opening.fc)
}

/// Whether the zk opening checks [`assert_shown`]: in a debug build, in this crate's tests and the provers' (feature
/// `test-hooks`). It costs a pass over the stack and keeps the message until level 0's rounds are done.
pub(crate) const CHECK_SHOWN: bool = cfg!(any(test, debug_assertions, feature = "test-hooks"));

/// Ties [`ShownMap`] to the prover: `sum_word f[word] unit(word)` over the zk stack's words `message` is `sent`, the
/// shown values as sent (each round's `h_j(0)` and `X^2` coefficient, then `mu` times the group claim's batching
/// power, which [`ShownMap`] folds into its group weights, then `y_0`). K'3 computes on the map, so a map that is
/// not what level 0 shows would check the wrong predicate.
pub(crate) fn assert_shown(opening: &Opening<'_>, message: &[F64], sent: &[F192]) {
    let shown = shown_map(opening);
    let lane = message.len() / LANES;
    let per_lane = parallel::map_collect(LANES, |u| {
        let mut t = [F192::ZERO; SHOWN_VALUES];
        for (c, &f) in message[u * lane..][..lane].iter().enumerate() {
            if f != F64::ZERO {
                for (x, y) in t.iter_mut().zip(shown.unit(u, c)) {
                    *x += y.mul_base(f);
                }
            }
        }
        t
    });
    let total = per_lane.iter().fold([F192::ZERO; SHOWN_VALUES], |mut acc, t| {
        for (a, &b) in acc.iter_mut().zip(t) {
            *a += b;
        }
        acc
    });
    assert_eq!(&total[..], sent, "the shown map is not what level 0 sent");
}

/// The zk opening's checks, K'2 (which gives K'1) and K'3, once level 0's rounds are done, and that the group claim's
/// batching power `lambda_g` is nonzero: at zero, `mu` would drop out of what [`ShownMap`] maps, and K'3 would not be
/// the exact predicate on what level 0 shows.
pub(crate) fn zk_opening_ok(opening: &Opening<'_>) -> bool {
    if opening.group_scale == F192::ZERO || !uniform_lanes_span_e(opening.fc) {
        return false;
    }
    let shown = shown_map(opening);
    let claims = opening.weights.public();
    let secret = opening.secret_words();
    kernel_hides(&Level0View {
        shown: &shown,
        claims: &claims,
        secret: &secret,
        fc: opening.fc,
    })
    .holds()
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

/// Test only (feature `test-hooks`): the next `n` zk-mode openings on this thread fail their check.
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
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// The kernel basis's vectors fold to zero: `e_v + sum_p a_(v,p) e_p = 0` for every lane.
    #[test]
    fn kernel_vectors_fold_to_zero() {
        let mut rng = StdRng::seed_from_u64(0xC3);
        for _ in 0..20 {
            let fc: Vec<F192> = (0..INITIAL_FOLDING_FACTOR).map(|_| rng.random()).collect();
            let kernel = Kernel::new(&fc).expect("random challenges span");
            let e = lane_weights(&fc);
            for v in (0..LANES).filter(|v| !kernel.pivots.contains(v)) {
                let folded = (kernel.pivots.iter().zip(&kernel.coefficients[v]))
                    .fold(e[v], |acc, (&p, &a)| acc + e[p].mul_base(a));
                assert_eq!(folded, F192::ZERO, "lane {v}");
            }
            assert!(lanes_span_e(&fc) && uniform_lanes_span_e(&fc));
        }
    }

    /// K'1 and K'2 fail when the weights fall in a `K`-line: challenges in `K`, where every weight is.
    #[test]
    fn challenges_in_k_fail_the_span() {
        let fc: Vec<F192> = (1..=INITIAL_FOLDING_FACTOR as u64)
            .map(|j| F192::new(j, 0, 0))
            .collect();
        assert!(!lanes_span_e(&fc) && !uniform_lanes_span_e(&fc));
        assert!(Kernel::new(&fc).is_none());
    }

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
