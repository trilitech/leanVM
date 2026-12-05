//! Carry-less products on two 64-bit lanes, for the wasm32 build.
//!
//! The Tezos smart-rollup PVM charges the same few ticks for every WebAssembly instruction,
//! whatever it does: an `i64x2.mul` costs what an `i64.mul` or a `local.get` costs. So on wasm32
//! the products of [`gf2_64::software`](super::gf2_64::software) run on 128-bit vectors whose two
//! lanes hold an operand and its bit reversal: one pass of the integer-multiply carry-less product
//! (BearSSL's `bmul64`) then yields the low word of a 64x64 product in lane 0 and its high word,
//! still reversed, in lane 1, for half the instructions of two scalar passes. A vector bit reversal
//! is a byte shuffle and two nibble-table lookups, a dozen instructions where the scalar one takes
//! about sixty.
//!
//! The kernels are written once against [`Lanes`]: [`Simd`] (wasm32 `simd128`) is the build the
//! rollup kernel runs, and [`Scalar`] (two `u64`s, every target) runs the same kernels natively, so
//! the tests compare them bit for bit against the scalar products on any host. Only integer SIMD is
//! used, which the PVM accepts (it rejects floating point only).
//!
//! Constant time is not a goal here: the wasm32 build verifies proofs, which are public.

// Natively only the tests run the kernels.
#![cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]

/// The four bit-class masks: bits `≡ p (mod 4)`.
pub(crate) const M: [u64; 4] = [
    0x1111_1111_1111_1111,
    0x2222_2222_2222_2222,
    0x4444_4444_4444_4444,
    0x8888_8888_8888_8888,
];

/// Lane-wise operations on two 64-bit lanes.
pub(crate) trait Lanes: Copy {
    /// `[lo, hi]`.
    fn new(lo: u64, hi: u64) -> Self;
    /// `x` in both lanes.
    fn splat(x: u64) -> Self;
    /// The two lanes.
    fn lanes(self) -> [u64; 2];
    fn xor(self, o: Self) -> Self;
    fn and(self, o: Self) -> Self;
    fn or(self, o: Self) -> Self;
    /// Lane-wise wrapping 64-bit integer product.
    fn mul(self, o: Self) -> Self;
    /// Lane-wise logical left shift by `N < 64`.
    fn shl<const N: u32>(self) -> Self;
    /// Lane-wise logical right shift by `N < 64`.
    fn shr<const N: u32>(self) -> Self;
    /// Lane-wise 64-bit bit reversal.
    fn rev(self) -> Self;
    /// `[a[0], b[0]]`.
    fn lo_lo(a: Self, b: Self) -> Self;
    /// `[a[1], b[1]]`.
    fn hi_hi(a: Self, b: Self) -> Self;
    /// `[a[0], b[1]]`.
    fn lo_hi(a: Self, b: Self) -> Self;
}

/// Two `u64` lanes in plain integer code: the reference build of the lane kernels.
#[cfg_attr(target_arch = "wasm32", allow(dead_code))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Scalar([u64; 2]);

impl Lanes for Scalar {
    #[inline(always)]
    fn new(lo: u64, hi: u64) -> Self {
        Self([lo, hi])
    }
    #[inline(always)]
    fn splat(x: u64) -> Self {
        Self([x, x])
    }
    #[inline(always)]
    fn lanes(self) -> [u64; 2] {
        self.0
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        Self([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1]])
    }
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        Self([self.0[0] & o.0[0], self.0[1] & o.0[1]])
    }
    #[inline(always)]
    fn or(self, o: Self) -> Self {
        Self([self.0[0] | o.0[0], self.0[1] | o.0[1]])
    }
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        Self([self.0[0].wrapping_mul(o.0[0]), self.0[1].wrapping_mul(o.0[1])])
    }
    #[inline(always)]
    fn shl<const N: u32>(self) -> Self {
        Self([self.0[0] << N, self.0[1] << N])
    }
    #[inline(always)]
    fn shr<const N: u32>(self) -> Self {
        Self([self.0[0] >> N, self.0[1] >> N])
    }
    #[inline(always)]
    fn rev(self) -> Self {
        Self([self.0[0].reverse_bits(), self.0[1].reverse_bits()])
    }
    #[inline(always)]
    fn lo_lo(a: Self, b: Self) -> Self {
        Self([a.0[0], b.0[0]])
    }
    #[inline(always)]
    fn hi_hi(a: Self, b: Self) -> Self {
        Self([a.0[1], b.0[1]])
    }
    #[inline(always)]
    fn lo_hi(a: Self, b: Self) -> Self {
        Self([a.0[0], b.0[1]])
    }
}

/// Two lanes of a wasm32 `v128`.
#[cfg(target_arch = "wasm32")]
#[derive(Clone, Copy)]
pub(crate) struct Simd(core::arch::wasm32::v128);

#[cfg(target_arch = "wasm32")]
mod simd {
    use super::{Lanes, Simd};
    use core::arch::wasm32::*;

    /// Nibble `n` reversed, in the high nibble of a byte.
    const REV_LO: v128 = u8x16(
        0x00, 0x80, 0x40, 0xC0, 0x20, 0xA0, 0x60, 0xE0, 0x10, 0x90, 0x50, 0xD0, 0x30, 0xB0, 0x70, 0xF0,
    );
    /// Nibble `n` reversed, in the low nibble of a byte.
    const REV_HI: v128 = u8x16(
        0x00, 0x08, 0x04, 0x0C, 0x02, 0x0A, 0x06, 0x0E, 0x01, 0x09, 0x05, 0x0D, 0x03, 0x0B, 0x07, 0x0F,
    );

    // On wasm the `simd128` intrinsics are safe to call anywhere: a module using them without
    // the feature fails validation instead of misbehaving. The kernels are inlined into
    // functions compiled with `simd128`, where the intrinsics inline in turn.
    impl Lanes for Simd {
        #[inline(always)]
        fn new(lo: u64, hi: u64) -> Self {
            Self(u64x2(lo, hi))
        }
        #[inline(always)]
        fn splat(x: u64) -> Self {
            Self(u64x2_splat(x))
        }
        #[inline(always)]
        fn lanes(self) -> [u64; 2] {
            [u64x2_extract_lane::<0>(self.0), u64x2_extract_lane::<1>(self.0)]
        }
        #[inline(always)]
        fn xor(self, o: Self) -> Self {
            Self(v128_xor(self.0, o.0))
        }
        #[inline(always)]
        fn and(self, o: Self) -> Self {
            Self(v128_and(self.0, o.0))
        }
        #[inline(always)]
        fn or(self, o: Self) -> Self {
            Self(v128_or(self.0, o.0))
        }
        #[inline(always)]
        fn mul(self, o: Self) -> Self {
            Self(i64x2_mul(self.0, o.0))
        }
        #[inline(always)]
        fn shl<const N: u32>(self) -> Self {
            Self(i64x2_shl(self.0, N))
        }
        #[inline(always)]
        fn shr<const N: u32>(self) -> Self {
            Self(u64x2_shr(self.0, N))
        }
        /// Reverse the bytes of each lane, then the bits of each byte by nibble lookups.
        #[inline(always)]
        fn rev(self) -> Self {
            let v = i8x16_shuffle::<7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8>(self.0, self.0);
            let lo = v128_and(v, u8x16_splat(0x0F));
            let hi = u8x16_shr(v, 4);
            Self(v128_or(i8x16_swizzle(REV_LO, lo), i8x16_swizzle(REV_HI, hi)))
        }
        #[inline(always)]
        fn lo_lo(a: Self, b: Self) -> Self {
            Self(i64x2_shuffle::<0, 2>(a.0, b.0))
        }
        #[inline(always)]
        fn hi_hi(a: Self, b: Self) -> Self {
            Self(i64x2_shuffle::<1, 3>(a.0, b.0))
        }
        #[inline(always)]
        fn lo_hi(a: Self, b: Self) -> Self {
            Self(i64x2_shuffle::<0, 3>(a.0, b.0))
        }
    }
}

/// An operand split into its four bit classes, or the unmasked class sums of a product.
pub(crate) type Classes<V> = [V; 4];

/// `x` split into its four bit classes, lane-wise.
#[inline(always)]
pub(crate) fn split<V: Lanes>(x: V) -> Classes<V> {
    [
        x.and(V::splat(M[0])),
        x.and(V::splat(M[1])),
        x.and(V::splat(M[2])),
        x.and(V::splat(M[3])),
    ]
}

/// XOR of two class vectors.
#[inline(always)]
pub(crate) fn xor<V: Lanes>(a: Classes<V>, b: Classes<V>) -> Classes<V> {
    [a[0].xor(b[0]), a[1].xor(b[1]), a[2].xor(b[2]), a[3].xor(b[3])]
}

/// The unmasked class sums of `x * y`, lane-wise: sum `c` XORs the integer products `x_p * y_q`
/// with `p + q ≡ c (mod 4)`; only the bits of class `c` in sum `c` are meaningful.
#[inline(always)]
pub(crate) fn bmul_raw<V: Lanes>(x: Classes<V>, y: Classes<V>) -> Classes<V> {
    [
        x[0].mul(y[0])
            .xor(x[1].mul(y[3]))
            .xor(x[2].mul(y[2]))
            .xor(x[3].mul(y[1])),
        x[0].mul(y[1])
            .xor(x[1].mul(y[0]))
            .xor(x[2].mul(y[3]))
            .xor(x[3].mul(y[2])),
        x[0].mul(y[2])
            .xor(x[1].mul(y[1]))
            .xor(x[2].mul(y[0]))
            .xor(x[3].mul(y[3])),
        x[0].mul(y[3])
            .xor(x[1].mul(y[2]))
            .xor(x[2].mul(y[1]))
            .xor(x[3].mul(y[0])),
    ]
}

/// Keep the meaningful bits of each class sum.
#[inline(always)]
pub(crate) fn finish<V: Lanes>(z: Classes<V>) -> V {
    z[0].and(V::splat(M[0]))
        .or(z[1].and(V::splat(M[1])))
        .or(z[2].and(V::splat(M[2])))
        .or(z[3].and(V::splat(M[3])))
}

/// `[x, rev(x)]` for each coefficient of `a` and of `b`: the lane layout whose product has the
/// low word of the carry-less product in lane 0 and the high word, reversed, in lane 1.
///
/// Three vector reversals for the six words: `[a0, a1]`, `[b0, b1]` and `[a2, b2]`.
#[inline(always)]
pub(crate) fn with_reversed3x2<V: Lanes>(a: [u64; 3], b: [u64; 3]) -> ([V; 3], [V; 3]) {
    let a01 = V::new(a[0], a[1]);
    let b01 = V::new(b[0], b[1]);
    let ab2 = V::new(a[2], b[2]);
    let (ra01, rb01, rab2) = (a01.rev(), b01.rev(), ab2.rev());
    (
        [V::lo_lo(a01, ra01), V::hi_hi(a01, ra01), V::lo_lo(ab2, rab2)],
        [V::lo_lo(b01, rb01), V::hi_hi(b01, rb01), V::hi_hi(ab2, rab2)],
    )
}

/// `[x, rev(x)]` for each coefficient of `a` and for `k`, in two vector reversals.
#[inline(always)]
pub(crate) fn with_reversed3x1<V: Lanes>(a: [u64; 3], k: u64) -> ([V; 3], V) {
    let a01 = V::new(a[0], a[1]);
    let a2k = V::new(a[2], k);
    let (ra01, ra2k) = (a01.rev(), a2k.rev());
    (
        [V::lo_lo(a01, ra01), V::hi_hi(a01, ra01), V::lo_lo(a2k, ra2k)],
        V::hi_hi(a2k, ra2k),
    )
}

/// Three finished lane products `[lo, z]` as `[lo, hi]` words.
///
/// Lane 1 `z` is the low word of `rev(a) * rev(b)`, the 127-bit reversal of `a * b`, so it holds
/// bits 126 down to 63 of the product: the high word is `rev(z) >> 1`, as in
/// [`bmul_finish_rev`](super::gf2_64::software::bmul_finish_rev).
#[inline(always)]
pub(crate) fn unreverse3<V: Lanes>(f: [V; 3]) -> [[u64; 2]; 3] {
    let h01 = V::hi_hi(f[0], f[1]).rev().shr::<1>();
    let h2 = f[2].rev().shr::<1>();
    [
        V::lo_lo(f[0], h01).lanes(),
        V::lo_hi(f[1], h01).lanes(),
        V::lo_hi(f[2], h2).lanes(),
    ]
}

/// [`reduce_words`](super::gf2_64::reduce_words) lane-wise: each lane's `lo + hi * x^64`
/// reduced modulo `x^64 + x^4 + x^3 + x + 1`.
#[inline(always)]
pub(crate) fn reduce2<V: Lanes>(lo: V, hi: V) -> V {
    let v = hi.xor(hi.shr::<63>()).xor(hi.shr::<61>()).xor(hi.shr::<60>());
    lo.xor(v).xor(v.shl::<1>()).xor(v.shl::<3>()).xor(v.shl::<4>())
}

/// Three finished lane products `[lo, z]` (as for [`unreverse3`]) reduced to three base-field
/// words, two coefficients to a vector.
#[inline(always)]
pub(crate) fn reduce3<V: Lanes>(f: [V; 3]) -> [u64; 3] {
    let h01 = V::hi_hi(f[0], f[1]).rev().shr::<1>();
    let h2 = f[2].rev().shr::<1>();
    let [r0, r1] = reduce2(V::lo_lo(f[0], f[1]), h01).lanes();
    let r2 = reduce2(f[2], V::hi_hi(h2, h2)).lanes()[0];
    [r0, r1, r2]
}

/// 64x64 carry-less product as `[low, high]` words.
#[cfg_attr(target_arch = "wasm32", allow(dead_code))]
#[inline(always)]
pub(crate) fn clmul_words<V: Lanes>(a: u64, b: u64) -> [u64; 2] {
    let ab = V::new(a, b);
    let r = ab.rev();
    let f = finish(bmul_raw(split(V::lo_lo(ab, r)), split(V::hi_hi(ab, r))));
    [f.lanes()[0], f.rev().shr::<1>().lanes()[1]]
}

/// [`clmul_words`] on wasm32 `simd128`.
#[cfg(target_arch = "wasm32")]
#[target_feature(enable = "simd128")]
pub(crate) fn clmul_words_simd(a: u64, b: u64) -> [u64; 2] {
    clmul_words::<Simd>(a, b)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::gf2_64::software;

    #[test]
    fn scalar_lanes_clmul_matches_software() {
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        };
        let edge = [
            0,
            1,
            2,
            3,
            u64::MAX,
            1 << 63,
            0x8000_0000_0000_0001,
            M[0],
            M[1],
            M[2],
            M[3],
        ];
        for &a in &edge {
            for &b in &edge {
                assert_eq!(clmul_words::<Scalar>(a, b), software::clmul_words(a, b));
            }
        }
        for _ in 0..20_000 {
            let (a, b) = (next(), next());
            assert_eq!(clmul_words::<Scalar>(a, b), software::clmul_words(a, b));
        }
    }

    /// Every lane operation and kernel step of the `simd128` build, against the plain `u64`
    /// lanes, bit for bit. Only the wasm32 test run (`.github/workflows/tzel-wasm32.yml`) has
    /// [`Simd`]; natively the kernels run on [`Scalar`] only.
    #[cfg(target_arch = "wasm32")]
    #[test]
    fn simd_lanes_match_scalar() {
        /// The lanes of every operation on `[a0, a1]` and `[b0, b1]`, in a fixed order.
        #[target_feature(enable = "simd128")]
        fn ops<V: Lanes>(a: [u64; 2], b: [u64; 2]) -> Vec<[u64; 2]> {
            let (x, y) = (V::new(a[0], a[1]), V::new(b[0], b[1]));
            let mut out = vec![
                x.lanes(),
                V::splat(a[0]).lanes(),
                V::splat(b[1]).lanes(),
                x.xor(y).lanes(),
                x.and(y).lanes(),
                x.or(y).lanes(),
                x.mul(y).lanes(),
                x.shl::<1>().lanes(),
                x.shl::<3>().lanes(),
                x.shl::<4>().lanes(),
                x.shl::<63>().lanes(),
                x.shr::<1>().lanes(),
                x.shr::<60>().lanes(),
                x.shr::<61>().lanes(),
                x.shr::<63>().lanes(),
                x.rev().lanes(),
                y.rev().lanes(),
                V::lo_lo(x, y).lanes(),
                V::hi_hi(x, y).lanes(),
                V::lo_hi(x, y).lanes(),
                finish(bmul_raw(split(x), split(y))).lanes(),
                finish(xor(split(x), split(y))).lanes(),
                reduce2(x, y).lanes(),
            ];
            let (ra, rb) = with_reversed3x2::<V>([a[0], a[1], b[0]], [b[1], a[1], a[0]]);
            out.extend(ra.iter().chain(&rb).map(|v| v.lanes()));
            let (ra, k) = with_reversed3x1::<V>([a[0], b[0], a[1]], b[1]);
            out.extend(ra.iter().chain([&k]).map(|v| v.lanes()));
            out.extend(unreverse3([x, y, x.xor(y)]));
            let [r0, r1, r2] = reduce3([x, y, x.and(y)]);
            out.extend([[r0, r1], [r2, 0]]);
            out
        }
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        };
        let edge = [
            0,
            1,
            u64::MAX,
            1 << 63,
            0x8000_0000_0000_0001,
            0x0123_4567_89AB_CDEF,
            M[0],
            M[3],
        ];
        let mut words: Vec<u64> = edge.to_vec();
        words.extend((0..64).map(|_| next()));
        for &a0 in &words {
            for &b1 in &words {
                let (a, b) = ([a0, next()], [next(), b1]);
                assert_eq!(ops::<Simd>(a, b), ops::<Scalar>(a, b), "a={a:x?} b={b:x?}");
                assert_eq!(
                    clmul_words_simd(a0, b1),
                    software::clmul_words(a0, b1),
                    "{a0:#x} * {b1:#x}"
                );
            }
        }
        for &a in &edge {
            for &b in &edge {
                assert_eq!(clmul_words_simd(a, b), software::clmul_words(a, b), "{a:#x} * {b:#x}");
            }
        }
    }
}
