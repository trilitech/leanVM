//! Portable F192 products for targets without carry-less multiply instructions (notably wasm32).
//!
//! Built on the integer-multiply carry-less product of [`crate::field::gf2_64::software`], with
//! no `u128` arithmetic. Each operand coefficient is split into bit classes (and bit-reversed for
//! the high words) once, the base products accumulate as unmasked class sums, and each output
//! word is masked (and reversed back) once.

use super::{F192, F192Unreduced};
use crate::field::gf2_64::software::{Classes, bmul_finish, bmul_finish_rev, bmul_raw, split, xor};
use crate::field::lanes::{self, Lanes, finish, reduce3, unreverse3, with_reversed3x1, with_reversed3x2};

/// Karatsuba over the three coefficients: six base products instead of nine.
///
/// With `P_i = a_i b_i` and `K_ij = (a_i + a_j)(b_i + b_j)`, the five schoolbook coefficients of
/// `y^0..y^4` are `P_0`, `K_01 + P_0 + P_1`, `K_02 + P_0 + P_1 + P_2`, `K_12 + P_1 + P_2`, `P_2`;
/// after the y-fold (`y^3 = y + 1`, `y^4 = y^2 + y`):
///
/// ```text
///     y^0:  P_0 + P_1 + P_2 + K_12
///     y^1:  P_0 + K_01 + K_12
///     y^2:  P_0 + P_1 + K_02
/// ```
///
/// Every step is GF(2)-linear, so it applies to the unmasked class sums of the low and high
/// halves separately.
#[inline(always)]
const fn karatsuba(a: [Classes; 3], b: [Classes; 3]) -> [Classes; 3] {
    let p0 = bmul_raw(a[0], b[0]);
    let p1 = bmul_raw(a[1], b[1]);
    let p2 = bmul_raw(a[2], b[2]);
    let k01 = bmul_raw(xor(a[0], a[1]), xor(b[0], b[1]));
    let k02 = bmul_raw(xor(a[0], a[2]), xor(b[0], b[2]));
    let k12 = bmul_raw(xor(a[1], a[2]), xor(b[1], b[2]));
    let p01 = xor(p0, p1);
    [xor(xor(p01, p2), k12), xor(xor(p0, k01), k12), xor(p01, k02)]
}

/// The coefficients of `e`, split.
#[inline(always)]
const fn split3(e: F192) -> [Classes; 3] {
    [split(e.c0), split(e.c1), split(e.c2)]
}

/// The coefficients of `e`, bit-reversed and split.
#[inline(always)]
const fn split3_rev(e: F192) -> [Classes; 3] {
    [
        split(e.c0.reverse_bits()),
        split(e.c1.reverse_bits()),
        split(e.c2.reverse_bits()),
    ]
}

/// The product, folded by `y^3 = y + 1` but not reduced in the base field.
///
/// On wasm32 the lane kernel [`mul_unreduced_lanes`] on `simd128`, elsewhere [`mul_unreduced_bmul`].
#[inline]
pub fn mul_unreduced(a: F192, b: F192) -> F192Unreduced {
    #[cfg(target_arch = "wasm32")]
    {
        simd::mul_unreduced(a, b)
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        mul_unreduced_bmul(a, b)
    }
}

/// The mixed product by a base-field scalar, unreduced.
///
/// On wasm32 the lane kernel [`mul_base_unreduced_lanes`] on `simd128`, elsewhere
/// [`mul_base_unreduced_bmul`].
#[inline]
pub fn mul_base_unreduced(a: F192, k: u64) -> F192Unreduced {
    #[cfg(target_arch = "wasm32")]
    {
        simd::mul_base_unreduced(a, k)
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        mul_base_unreduced_bmul(a, k)
    }
}

/// [`mul_unreduced`] on scalar integer multiplies.
#[cfg_attr(target_arch = "wasm32", allow(dead_code))]
pub(crate) fn mul_unreduced_bmul(a: F192, b: F192) -> F192Unreduced {
    let lo = karatsuba(split3(a), split3(b)).map(bmul_finish);
    let hi = karatsuba(split3_rev(a), split3_rev(b)).map(bmul_finish_rev);
    F192Unreduced::from_words([[lo[0], hi[0]], [lo[1], hi[1]], [lo[2], hi[2]]])
}

/// [`mul_base_unreduced`] on scalar integer multiplies: three base products sharing `k`'s split.
#[cfg_attr(target_arch = "wasm32", allow(dead_code))]
pub(crate) fn mul_base_unreduced_bmul(a: F192, k: u64) -> F192Unreduced {
    let (kl, kh) = (split(k), split(k.reverse_bits()));
    let (al, ah) = (split3(a), split3_rev(a));
    F192Unreduced::from_words(std::array::from_fn(|i| {
        [bmul_finish(bmul_raw(al[i], kl)), bmul_finish_rev(bmul_raw(ah[i], kh))]
    }))
}

/// [`mul_unreduced`] as `[low, high]` words per coefficient, on two-lane vectors `V` whose lanes
/// hold each operand coefficient and its bit reversal (see [`crate::field::lanes`]).
///
/// The same Karatsuba as [`karatsuba`], each base product computed once for both of its words:
/// lane 0 of a vector product is the low word, lane 1 the high word reversed. Each product is
/// masked down to one vector before the Karatsuba sums, which then cost one XOR each rather than
/// one per bit class.
#[cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]
#[inline(always)]
pub(crate) fn mul_unreduced_lanes<V: Lanes>(a: F192, b: F192) -> [[u64; 2]; 3] {
    unreverse3(products_lanes::<V>(a, b))
}

/// [`mul`] on two-lane vectors: [`mul_unreduced_lanes`] with the reduction done in the lanes.
#[cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]
#[inline(always)]
pub(crate) fn mul_lanes<V: Lanes>(a: F192, b: F192) -> F192 {
    let [c0, c1, c2] = reduce3(products_lanes::<V>(a, b));
    F192 { c0, c1, c2 }
}

/// The three y-folded coefficients of `a * b` as finished lane products `[lo, z]`.
#[inline(always)]
fn products_lanes<V: Lanes>(a: F192, b: F192) -> [V; 3] {
    let ([a0, a1, a2], [b0, b1, b2]) = with_reversed3x2::<V>([a.c0, a.c1, a.c2], [b.c0, b.c1, b.c2]);
    // No `array::map` here or below: it may stay an outlined call compiled without `simd128`.
    let [a0, a1, a2] = [lanes::split(a0), lanes::split(a1), lanes::split(a2)];
    let [b0, b1, b2] = [lanes::split(b0), lanes::split(b1), lanes::split(b2)];
    let p0 = finish(lanes::bmul_raw(a0, b0));
    let p1 = finish(lanes::bmul_raw(a1, b1));
    let p2 = finish(lanes::bmul_raw(a2, b2));
    let k01 = finish(lanes::bmul_raw(lanes::xor(a0, a1), lanes::xor(b0, b1)));
    let k02 = finish(lanes::bmul_raw(lanes::xor(a0, a2), lanes::xor(b0, b2)));
    let k12 = finish(lanes::bmul_raw(lanes::xor(a1, a2), lanes::xor(b1, b2)));
    let p01 = p0.xor(p1);
    [p01.xor(p2).xor(k12), p0.xor(k01).xor(k12), p01.xor(k02)]
}

/// [`mul_base_unreduced`] as `[low, high]` words per coefficient, on two-lane vectors.
#[cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]
#[inline(always)]
pub(crate) fn mul_base_unreduced_lanes<V: Lanes>(a: F192, k: u64) -> [[u64; 2]; 3] {
    unreverse3(base_products_lanes::<V>(a, k))
}

/// The reduced mixed product on two-lane vectors, reduced in the lanes.
#[cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]
#[inline(always)]
pub(crate) fn mul_base_lanes<V: Lanes>(a: F192, k: u64) -> F192 {
    let [c0, c1, c2] = reduce3(base_products_lanes::<V>(a, k));
    F192 { c0, c1, c2 }
}

/// The three products `a_i * k` as finished lane products `[lo, z]`.
#[inline(always)]
fn base_products_lanes<V: Lanes>(a: F192, k: u64) -> [V; 3] {
    let ([a0, a1, a2], kk) = with_reversed3x1::<V>([a.c0, a.c1, a.c2], k);
    let kl = lanes::split(kk);
    [
        finish(lanes::bmul_raw(lanes::split(a0), kl)),
        finish(lanes::bmul_raw(lanes::split(a1), kl)),
        finish(lanes::bmul_raw(lanes::split(a2), kl)),
    ]
}

/// The lane kernels on wasm32 `simd128`.
#[cfg(target_arch = "wasm32")]
pub(super) mod simd {
    use super::{F192, F192Unreduced, mul_base_lanes, mul_base_unreduced_lanes, mul_lanes, mul_unreduced_lanes};
    use crate::field::lanes::Simd;

    #[target_feature(enable = "simd128")]
    pub(super) fn mul_unreduced(a: F192, b: F192) -> F192Unreduced {
        F192Unreduced::from_words(mul_unreduced_lanes::<Simd>(a, b))
    }

    #[target_feature(enable = "simd128")]
    pub(super) fn mul(a: F192, b: F192) -> F192 {
        mul_lanes::<Simd>(a, b)
    }

    #[target_feature(enable = "simd128")]
    pub(crate) fn mul_base(a: F192, k: u64) -> F192 {
        mul_base_lanes::<Simd>(a, k)
    }

    #[target_feature(enable = "simd128")]
    pub(super) fn mul_base_unreduced(a: F192, k: u64) -> F192Unreduced {
        F192Unreduced::from_words(mul_base_unreduced_lanes::<Simd>(a, k))
    }
}

/// The reduced product. On wasm32 the lane kernel [`mul_lanes`] on `simd128`.
#[inline]
pub fn mul(a: F192, b: F192) -> F192 {
    #[cfg(target_arch = "wasm32")]
    {
        simd::mul(a, b)
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        mul_unreduced(a, b).reduce()
    }
}

/// The previous schoolbook product on the bit-serial 64x64 product, kept as a reference.
#[cfg(test)]
pub fn mul_unreduced_schoolbook(a: F192, b: F192) -> F192Unreduced {
    use crate::field::gf2_64::software::clmul_schoolbook;
    let (a, b) = ([a.c0, a.c1, a.c2], [b.c0, b.c1, b.c2]);
    let mut e = [0u128; 5];
    // a_i * b_j lands on y^(i + j).
    for i in 0..3 {
        for j in 0..3 {
            e[i + j] ^= clmul_schoolbook(a[i], b[j]);
        }
    }
    // y^3 = y + 1 and y^4 = y^2 + y.
    F192Unreduced::from_wide([e[0] ^ e[3], e[1] ^ e[3] ^ e[4], e[2] ^ e[4]])
}
