//! The wasm32 backend: `simd128`, for the Tezos smart-rollup PVM.
//!
//! The PVM charges the same ticks for every WebAssembly instruction, so a 128-bit vector
//! instruction does four 32-bit operations for the price of one. It accepts integer SIMD
//! (it rejects only floating point).
//!
//! - [`compress`]: one compression with the state as four row vectors, the four G of a column
//!   or diagonal step in parallel (the layout of the reference SSE implementation).
//! - [`Wasm4`]: the batched backend, four inputs one lane each.

use super::batch::Lanes32;
use super::{IV, OUT_LEN};
use core::arch::wasm32::*;

/// Rotate each 32-bit lane right by `N`: a byte shuffle for 16 and 8, two shifts otherwise.
#[inline(always)]
fn rotr<const N: u32>(v: v128) -> v128 {
    match N {
        16 => i8x16_shuffle::<2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13>(v, v),
        8 => i8x16_shuffle::<1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12>(v, v),
        _ => v128_or(u32x4_shr(v, N), u32x4_shl(v, 32 - N)),
    }
}

/// The four G of one step, lane `i` of each row being G `i`'s operand.
macro_rules! g {
    ($a:ident, $b:ident, $c:ident, $d:ident, $mx:expr, $my:expr) => {
        $a = i32x4_add(i32x4_add($a, $b), $mx);
        $d = rotr::<16>(v128_xor($d, $a));
        $c = i32x4_add($c, $d);
        $b = rotr::<12>(v128_xor($b, $c));
        $a = i32x4_add(i32x4_add($a, $b), $my);
        $d = rotr::<8>(v128_xor($d, $a));
        $c = i32x4_add($c, $d);
        $b = rotr::<7>(v128_xor($b, $c));
    };
}

/// One round with message schedule `s`: the column step, then the diagonal step on rows rotated
/// so that each diagonal lines up in one lane.
macro_rules! round {
    ($a:ident, $b:ident, $c:ident, $d:ident, $m:ident,
     [$s0:expr, $s1:expr, $s2:expr, $s3:expr, $s4:expr, $s5:expr, $s6:expr, $s7:expr,
      $s8:expr, $s9:expr, $s10:expr, $s11:expr, $s12:expr, $s13:expr, $s14:expr, $s15:expr]) => {
        g!(
            $a,
            $b,
            $c,
            $d,
            u32x4($m[$s0], $m[$s2], $m[$s4], $m[$s6]),
            u32x4($m[$s1], $m[$s3], $m[$s5], $m[$s7])
        );
        $b = i32x4_shuffle::<1, 2, 3, 0>($b, $b);
        $c = i32x4_shuffle::<2, 3, 0, 1>($c, $c);
        $d = i32x4_shuffle::<3, 0, 1, 2>($d, $d);
        g!(
            $a,
            $b,
            $c,
            $d,
            u32x4($m[$s8], $m[$s10], $m[$s12], $m[$s14]),
            u32x4($m[$s9], $m[$s11], $m[$s13], $m[$s15])
        );
        $b = i32x4_shuffle::<3, 0, 1, 2>($b, $b);
        $c = i32x4_shuffle::<2, 3, 0, 1>($c, $c);
        $d = i32x4_shuffle::<1, 2, 3, 0>($d, $d);
    };
}

/// The BLAKE2s compression (RFC 7693), as [`super::compress_portable`].
#[target_feature(enable = "simd128")]
pub(super) fn compress(h: &mut [u32; 8], m: &[u32; 16], t: u64, last: bool) {
    let h0 = u32x4(h[0], h[1], h[2], h[3]);
    let h1 = u32x4(h[4], h[5], h[6], h[7]);
    let (mut a, mut b) = (h0, h1);
    let mut c = u32x4(IV[0], IV[1], IV[2], IV[3]);
    let f0 = (last as u32).wrapping_neg();
    let mut d = u32x4(IV[4] ^ t as u32, IV[5] ^ (t >> 32) as u32, IV[6] ^ f0, IV[7]);
    round!(a, b, c, d, m, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
    round!(a, b, c, d, m, [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]);
    round!(a, b, c, d, m, [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4]);
    round!(a, b, c, d, m, [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]);
    round!(a, b, c, d, m, [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]);
    round!(a, b, c, d, m, [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9]);
    round!(a, b, c, d, m, [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]);
    round!(a, b, c, d, m, [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]);
    round!(a, b, c, d, m, [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]);
    round!(a, b, c, d, m, [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]);
    // Feed-forward: h[i] ^= v[i] ^ v[i + 8].
    let lo = v128_xor(h0, v128_xor(a, c));
    let hi = v128_xor(h1, v128_xor(b, d));
    h[0] = u32x4_extract_lane::<0>(lo);
    h[1] = u32x4_extract_lane::<1>(lo);
    h[2] = u32x4_extract_lane::<2>(lo);
    h[3] = u32x4_extract_lane::<3>(lo);
    h[4] = u32x4_extract_lane::<0>(hi);
    h[5] = u32x4_extract_lane::<1>(hi);
    h[6] = u32x4_extract_lane::<2>(hi);
    h[7] = u32x4_extract_lane::<3>(hi);
}

/// `simd128`: four lanes.
#[derive(Clone, Copy)]
pub(super) struct Wasm4(v128);

/// Transpose four vectors of four words: `out[j][i] = in[i][j]`.
#[inline(always)]
fn transpose4(a: v128, b: v128, c: v128, d: v128) -> [v128; 4] {
    let ab0 = i32x4_shuffle::<0, 4, 1, 5>(a, b);
    let ab1 = i32x4_shuffle::<2, 6, 3, 7>(a, b);
    let cd0 = i32x4_shuffle::<0, 4, 1, 5>(c, d);
    let cd1 = i32x4_shuffle::<2, 6, 3, 7>(c, d);
    [
        i64x2_shuffle::<0, 2>(ab0, cd0),
        i64x2_shuffle::<1, 3>(ab0, cd0),
        i64x2_shuffle::<0, 2>(ab1, cd1),
        i64x2_shuffle::<1, 3>(ab1, cd1),
    ]
}

// On wasm the `simd128` intrinsics are safe to call anywhere: a module using them without the
// feature fails validation instead of misbehaving. The batch walk that calls these methods is
// compiled with `simd128`, so they inline there.
impl Lanes32 for Wasm4 {
    const WIDTH: usize = 4;
    // One group: the PVM runs one instruction at a time, so nothing gains from interleaving.
    const TRANSPOSE_AHEAD: bool = false;

    #[inline(always)]
    unsafe fn load(p: *const u32) -> Self {
        // SAFETY: the caller guarantees 4 readable words at `p`; the load is unaligned.
        Self(unsafe { v128_load(p.cast()) })
    }
    #[inline(always)]
    unsafe fn store(self, p: *mut u32) {
        // SAFETY: the caller guarantees 4 writable words at `p`; the store is unaligned.
        unsafe { v128_store(p.cast(), self.0) }
    }
    #[inline(always)]
    fn splat(x: u32) -> Self {
        Self(u32x4_splat(x))
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(i32x4_add(self.0, o.0))
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        Self(v128_xor(self.0, o.0))
    }
    #[inline(always)]
    fn rotr<const N: u32>(self) -> Self {
        Self(rotr::<N>(self.0))
    }

    /// Four 4x4 transposes, one per quarter of the block.
    #[inline(always)]
    unsafe fn transpose(src: *const u8, stride: usize, block: &mut [Self; 16]) {
        for q in 0..4 {
            // SAFETY: load `i` reads bytes `16 * q..16 * q + 16` of input `i < 4`, inside the 64
            // readable bytes the caller guarantees per input; wasm32 is little-endian.
            let [a, b, c, d] = unsafe {
                [
                    v128_load(src.add(16 * q).cast()),
                    v128_load(src.add(stride + 16 * q).cast()),
                    v128_load(src.add(2 * stride + 16 * q).cast()),
                    v128_load(src.add(3 * stride + 16 * q).cast()),
                ]
            };
            let [o0, o1, o2, o3] = transpose4(a, b, c, d);
            block[4 * q] = Self(o0);
            block[4 * q + 1] = Self(o1);
            block[4 * q + 2] = Self(o2);
            block[4 * q + 3] = Self(o3);
        }
    }

    /// The same network over the eight chaining words.
    #[inline(always)]
    unsafe fn store_digests(h: &[Self; 8], out: *mut u8) {
        for half in 0..2 {
            let [a, b, c, d] = [h[4 * half].0, h[4 * half + 1].0, h[4 * half + 2].0, h[4 * half + 3].0];
            let o = transpose4(a, b, c, d);
            for (lane, o) in o.into_iter().enumerate() {
                // SAFETY: each store writes 16 bytes at `lane * 32 + 16 * half` with `lane < 4`,
                // inside the `4 * 32` writable bytes the caller guarantees.
                unsafe { v128_store(out.add(lane * OUT_LEN + 16 * half).cast(), o) };
            }
        }
    }
}
