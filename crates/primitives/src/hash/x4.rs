//! Four-lane BLAKE2s kernels for the wasm32 build, which runs them on `simd128`.
//!
//! The Tezos smart-rollup PVM charges the same ticks for every WebAssembly instruction, so a
//! 128-bit vector instruction does four 32-bit operations for the price of one. It accepts integer
//! SIMD (it rejects only floating point).
//!
//! - [`compress`]: one compression with the state as four row vectors, the four G of a column
//!   or diagonal step in parallel (the layout of the reference SSE implementation).
//! - [`X4`]: the batched backend, four inputs one lane each.
//!
//! Both are written once against [`U32x4`]: [`Simd4`] (wasm32 `simd128`) is the build the kernel
//! runs, [`Scalar4`] (four `u32`s, every target) runs the same code natively for the tests.

// Natively only the tests run the kernels.
#![cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]

use super::batch::Lanes32;
use super::{IV, OUT_LEN};

/// Four 32-bit lanes.
pub(super) trait U32x4: Copy {
    fn new(a: u32, b: u32, c: u32, d: u32) -> Self;
    fn splat(x: u32) -> Self;
    /// Sixteen little-endian bytes, unaligned.
    ///
    /// # Safety
    /// `p` must be valid for reads of 16 bytes.
    unsafe fn load(p: *const u8) -> Self;
    /// Sixteen little-endian bytes, unaligned.
    ///
    /// # Safety
    /// `p` must be valid for writes of 16 bytes.
    unsafe fn store(self, p: *mut u8);
    fn lanes(self) -> [u32; 4];
    /// Lane-wise wrapping addition.
    fn add(self, o: Self) -> Self;
    fn xor(self, o: Self) -> Self;
    /// Rotate each lane right by `N`, one of 16, 12, 8, 7.
    fn rotr<const N: u32>(self) -> Self;
    /// Lane `i` of the result is lane `(i + K) % 4`, for `K` in 1..4.
    fn rot_lanes<const K: usize>(self) -> Self;
    /// `[a0, b0, a1, b1]`.
    fn zip_lo(a: Self, b: Self) -> Self;
    /// `[a2, b2, a3, b3]`.
    fn zip_hi(a: Self, b: Self) -> Self;
    /// `[a0, a1, b0, b1]`.
    fn lo_halves(a: Self, b: Self) -> Self;
    /// `[a2, a3, b2, b3]`.
    fn hi_halves(a: Self, b: Self) -> Self;
}

/// Four `u32` lanes in plain integer code: the reference build of the kernels.
#[cfg_attr(target_arch = "wasm32", allow(dead_code))]
#[derive(Clone, Copy)]
pub(super) struct Scalar4([u32; 4]);

impl U32x4 for Scalar4 {
    #[inline(always)]
    fn new(a: u32, b: u32, c: u32, d: u32) -> Self {
        Self([a, b, c, d])
    }
    #[inline(always)]
    fn splat(x: u32) -> Self {
        Self([x; 4])
    }
    #[inline(always)]
    unsafe fn load(p: *const u8) -> Self {
        // SAFETY: the caller guarantees 16 readable bytes at `p`.
        let b: [u8; 16] = unsafe { p.cast::<[u8; 16]>().read_unaligned() };
        Self(std::array::from_fn(|i| {
            u32::from_le_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]])
        }))
    }
    #[inline(always)]
    unsafe fn store(self, p: *mut u8) {
        for (i, w) in self.0.iter().enumerate() {
            // SAFETY: the caller guarantees 16 writable bytes at `p`, and `i < 4`.
            unsafe { p.add(4 * i).cast::<[u8; 4]>().write_unaligned(w.to_le_bytes()) };
        }
    }
    #[inline(always)]
    fn lanes(self) -> [u32; 4] {
        self.0
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i].wrapping_add(o.0[i])))
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] ^ o.0[i]))
    }
    #[inline(always)]
    fn rotr<const N: u32>(self) -> Self {
        Self(self.0.map(|x| x.rotate_right(N)))
    }
    #[inline(always)]
    fn rot_lanes<const K: usize>(self) -> Self {
        Self(std::array::from_fn(|i| self.0[(i + K) % 4]))
    }
    #[inline(always)]
    fn zip_lo(a: Self, b: Self) -> Self {
        Self([a.0[0], b.0[0], a.0[1], b.0[1]])
    }
    #[inline(always)]
    fn zip_hi(a: Self, b: Self) -> Self {
        Self([a.0[2], b.0[2], a.0[3], b.0[3]])
    }
    #[inline(always)]
    fn lo_halves(a: Self, b: Self) -> Self {
        Self([a.0[0], a.0[1], b.0[0], b.0[1]])
    }
    #[inline(always)]
    fn hi_halves(a: Self, b: Self) -> Self {
        Self([a.0[2], a.0[3], b.0[2], b.0[3]])
    }
}

/// Four lanes of a wasm32 `v128`.
#[cfg(target_arch = "wasm32")]
#[derive(Clone, Copy)]
pub(super) struct Simd4(core::arch::wasm32::v128);

// On wasm the `simd128` intrinsics are safe to call anywhere: a module using them without the
// feature fails validation instead of misbehaving. The kernels are inlined into functions compiled
// with `simd128`, where the intrinsics inline in turn.
#[cfg(target_arch = "wasm32")]
impl U32x4 for Simd4 {
    #[inline(always)]
    fn new(a: u32, b: u32, c: u32, d: u32) -> Self {
        Self(core::arch::wasm32::u32x4(a, b, c, d))
    }
    #[inline(always)]
    fn splat(x: u32) -> Self {
        Self(core::arch::wasm32::u32x4_splat(x))
    }
    #[inline(always)]
    unsafe fn load(p: *const u8) -> Self {
        // SAFETY: the caller guarantees 16 readable bytes at `p`; the load is unaligned, and
        // wasm32 is little-endian.
        Self(unsafe { core::arch::wasm32::v128_load(p.cast()) })
    }
    #[inline(always)]
    unsafe fn store(self, p: *mut u8) {
        // SAFETY: the caller guarantees 16 writable bytes at `p`; the store is unaligned.
        unsafe { core::arch::wasm32::v128_store(p.cast(), self.0) }
    }
    #[inline(always)]
    fn lanes(self) -> [u32; 4] {
        use core::arch::wasm32::u32x4_extract_lane as x;
        [x::<0>(self.0), x::<1>(self.0), x::<2>(self.0), x::<3>(self.0)]
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(core::arch::wasm32::i32x4_add(self.0, o.0))
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        Self(core::arch::wasm32::v128_xor(self.0, o.0))
    }
    /// A byte shuffle for 16 and 8, two shifts otherwise.
    #[inline(always)]
    fn rotr<const N: u32>(self) -> Self {
        use core::arch::wasm32::*;
        let v = self.0;
        Self(match N {
            16 => i8x16_shuffle::<2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13>(v, v),
            8 => i8x16_shuffle::<1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12>(v, v),
            _ => v128_or(u32x4_shr(v, N), u32x4_shl(v, 32 - N)),
        })
    }
    #[inline(always)]
    fn rot_lanes<const K: usize>(self) -> Self {
        use core::arch::wasm32::i32x4_shuffle;
        let v = self.0;
        Self(match K {
            1 => i32x4_shuffle::<1, 2, 3, 0>(v, v),
            2 => i32x4_shuffle::<2, 3, 0, 1>(v, v),
            _ => i32x4_shuffle::<3, 0, 1, 2>(v, v),
        })
    }
    #[inline(always)]
    fn zip_lo(a: Self, b: Self) -> Self {
        Self(core::arch::wasm32::i32x4_shuffle::<0, 4, 1, 5>(a.0, b.0))
    }
    #[inline(always)]
    fn zip_hi(a: Self, b: Self) -> Self {
        Self(core::arch::wasm32::i32x4_shuffle::<2, 6, 3, 7>(a.0, b.0))
    }
    #[inline(always)]
    fn lo_halves(a: Self, b: Self) -> Self {
        Self(core::arch::wasm32::i64x2_shuffle::<0, 2>(a.0, b.0))
    }
    #[inline(always)]
    fn hi_halves(a: Self, b: Self) -> Self {
        Self(core::arch::wasm32::i64x2_shuffle::<1, 3>(a.0, b.0))
    }
}

/// The four G of one step, lane `i` of each row being G `i`'s operand.
macro_rules! g {
    ($a:ident, $b:ident, $c:ident, $d:ident, $mx:expr, $my:expr) => {
        $a = $a.add($b).add($mx);
        $d = $d.xor($a).rotr::<16>();
        $c = $c.add($d);
        $b = $b.xor($c).rotr::<12>();
        $a = $a.add($b).add($my);
        $d = $d.xor($a).rotr::<8>();
        $c = $c.add($d);
        $b = $b.xor($c).rotr::<7>();
    };
}

/// One round with message schedule `s`: the column step, then the diagonal step on rows rotated
/// so that each diagonal lines up in one lane.
macro_rules! round {
    ($V:ty, $a:ident, $b:ident, $c:ident, $d:ident, $m:ident,
     [$s0:expr, $s1:expr, $s2:expr, $s3:expr, $s4:expr, $s5:expr, $s6:expr, $s7:expr,
      $s8:expr, $s9:expr, $s10:expr, $s11:expr, $s12:expr, $s13:expr, $s14:expr, $s15:expr]) => {
        g!(
            $a,
            $b,
            $c,
            $d,
            <$V>::new($m[$s0], $m[$s2], $m[$s4], $m[$s6]),
            <$V>::new($m[$s1], $m[$s3], $m[$s5], $m[$s7])
        );
        // Lane i of b, c, d to v[4 + (i + 1) % 4], v[8 + (i + 2) % 4], v[12 + (i + 3) % 4].
        $b = $b.rot_lanes::<1>();
        $c = $c.rot_lanes::<2>();
        $d = $d.rot_lanes::<3>();
        g!(
            $a,
            $b,
            $c,
            $d,
            <$V>::new($m[$s8], $m[$s10], $m[$s12], $m[$s14]),
            <$V>::new($m[$s9], $m[$s11], $m[$s13], $m[$s15])
        );
        $b = $b.rot_lanes::<3>();
        $c = $c.rot_lanes::<2>();
        $d = $d.rot_lanes::<1>();
    };
}

/// The BLAKE2s compression (RFC 7693), as [`super::compress_portable`], on four-lane rows.
#[inline(always)]
pub(super) fn compress<V: U32x4>(h: &mut [u32; 8], m: &[u32; 16], t: u64, last: bool) {
    let h0 = V::new(h[0], h[1], h[2], h[3]);
    let h1 = V::new(h[4], h[5], h[6], h[7]);
    let (mut a, mut b) = (h0, h1);
    let mut c = V::new(IV[0], IV[1], IV[2], IV[3]);
    let f0 = (last as u32).wrapping_neg();
    let mut d = V::new(IV[4] ^ t as u32, IV[5] ^ (t >> 32) as u32, IV[6] ^ f0, IV[7]);
    round!(V, a, b, c, d, m, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
    round!(V, a, b, c, d, m, [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]);
    round!(V, a, b, c, d, m, [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4]);
    round!(V, a, b, c, d, m, [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]);
    round!(V, a, b, c, d, m, [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]);
    round!(V, a, b, c, d, m, [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9]);
    round!(V, a, b, c, d, m, [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]);
    round!(V, a, b, c, d, m, [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]);
    round!(V, a, b, c, d, m, [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]);
    round!(V, a, b, c, d, m, [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]);
    // Feed-forward: h[i] ^= v[i] ^ v[i + 8].
    let [l0, l1, l2, l3] = h0.xor(a).xor(c).lanes();
    let [u0, u1, u2, u3] = h1.xor(b).xor(d).lanes();
    *h = [l0, l1, l2, l3, u0, u1, u2, u3];
}

/// [`compress`] on wasm32 `simd128`.
#[cfg(target_arch = "wasm32")]
#[target_feature(enable = "simd128")]
pub(super) fn compress_simd(h: &mut [u32; 8], m: &[u32; 16], t: u64, last: bool) {
    compress::<Simd4>(h, m, t, last);
}

/// The batched backend on four-lane vectors: four inputs, one lane each.
#[derive(Clone, Copy)]
pub(super) struct X4<V>(V);

/// Transpose four vectors of four words: `out[j][i] = in[i][j]`.
#[inline(always)]
fn transpose4<V: U32x4>(a: V, b: V, c: V, d: V) -> [V; 4] {
    let (ab0, ab1) = (V::zip_lo(a, b), V::zip_hi(a, b));
    let (cd0, cd1) = (V::zip_lo(c, d), V::zip_hi(c, d));
    [
        V::lo_halves(ab0, cd0),
        V::hi_halves(ab0, cd0),
        V::lo_halves(ab1, cd1),
        V::hi_halves(ab1, cd1),
    ]
}

impl<V: U32x4> Lanes32 for X4<V> {
    const WIDTH: usize = 4;
    // One group, transposed in place: the PVM runs one instruction at a time, so nothing gains
    // from interleaving or from transposing ahead.
    const TRANSPOSE_AHEAD: bool = false;

    #[inline(always)]
    unsafe fn load(p: *const u32) -> Self {
        // SAFETY: the caller guarantees 4 readable words at `p`.
        Self(unsafe { V::load(p.cast()) })
    }
    #[inline(always)]
    unsafe fn store(self, p: *mut u32) {
        // SAFETY: the caller guarantees 4 writable words at `p`.
        unsafe { self.0.store(p.cast()) }
    }
    #[inline(always)]
    fn splat(x: u32) -> Self {
        Self(V::splat(x))
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(self.0.add(o.0))
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        Self(self.0.xor(o.0))
    }
    #[inline(always)]
    fn rotr<const N: u32>(self) -> Self {
        Self(self.0.rotr::<N>())
    }

    /// Four 4x4 transposes, one per quarter of the block.
    #[inline(always)]
    unsafe fn transpose(src: *const u8, stride: usize, block: &mut [Self; 16]) {
        for q in 0..4 {
            // SAFETY: load `i` reads bytes `16 * q..16 * q + 16` of input `i < 4`, inside the 64
            // readable bytes the caller guarantees per input.
            let [a, b, c, d] = unsafe {
                [
                    V::load(src.add(16 * q)),
                    V::load(src.add(stride + 16 * q)),
                    V::load(src.add(2 * stride + 16 * q)),
                    V::load(src.add(3 * stride + 16 * q)),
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
            let [o0, o1, o2, o3] = transpose4(a, b, c, d);
            // SAFETY: each store writes 16 bytes at `lane * 32 + 16 * half` with `lane < 4`,
            // inside the `4 * 32` writable bytes the caller guarantees.
            unsafe {
                o0.store(out.add(16 * half));
                o1.store(out.add(OUT_LEN + 16 * half));
                o2.store(out.add(2 * OUT_LEN + 16 * half));
                o3.store(out.add(3 * OUT_LEN + 16 * half));
            }
        }
    }
}

/// The `simd128` lanes against the plain `u32` lanes. Only the wasm32 test run
/// (`.github/workflows/tzel-wasm32.yml`) has [`Simd4`]; natively the kernels run on [`Scalar4`].
#[cfg(all(test, target_arch = "wasm32"))]
mod tests {
    use super::*;
    use crate::test_util::Rng;

    /// The lanes of every operation on `a` and `b`, and of `transpose4`, in a fixed order.
    #[target_feature(enable = "simd128")]
    fn ops<V: U32x4>(a: [u32; 4], b: [u32; 4], bytes: &[u8; 20]) -> Vec<[u32; 4]> {
        let (x, y) = (V::new(a[0], a[1], a[2], a[3]), V::new(b[0], b[1], b[2], b[3]));
        let mut stored = [0u8; 20];
        // SAFETY: `bytes` and `stored` hold 20 bytes, so 16 from offset 1 or 3 are in bounds.
        let (loaded, stored) = unsafe {
            let l = V::load(bytes.as_ptr().add(1));
            l.xor(y).store(stored.as_mut_ptr().add(3));
            (l, stored)
        };
        let word = |i: usize| u32::from_le_bytes(stored[i..i + 4].try_into().unwrap());
        let mut out = vec![
            x.lanes(),
            V::splat(a[2]).lanes(),
            loaded.lanes(),
            [word(3), word(7), word(11), word(15)],
            [word(0) & 0xFF_FFFF, stored[19].into(), 0, 0],
            x.add(y).lanes(),
            x.xor(y).lanes(),
            x.rotr::<16>().lanes(),
            x.rotr::<12>().lanes(),
            x.rotr::<8>().lanes(),
            x.rotr::<7>().lanes(),
            x.rot_lanes::<1>().lanes(),
            x.rot_lanes::<2>().lanes(),
            x.rot_lanes::<3>().lanes(),
            V::zip_lo(x, y).lanes(),
            V::zip_hi(x, y).lanes(),
            V::lo_halves(x, y).lanes(),
            V::hi_halves(x, y).lanes(),
        ];
        let z = x.add(y).rotr::<7>();
        out.extend(transpose4(x, y, z, loaded).map(V::lanes));
        out
    }

    #[test]
    fn simd4_lanes_match_scalar4() {
        let mut rng = Rng::new(51);
        let edge = [0u32, 1, u32::MAX, 1 << 31, 0x8000_0001, 0x0123_4567];
        for i in 0..4_000 {
            let mut lanes = || -> [u32; 4] {
                std::array::from_fn(|_| match rng.next_u32() % 4 {
                    0 => edge[rng.next_u32() as usize % edge.len()],
                    _ => rng.next_u32(),
                })
            };
            let (a, b) = (lanes(), lanes());
            let bytes: [u8; 20] = std::array::from_fn(|j| (i * 7 + j * 29) as u8);
            assert_eq!(
                ops::<Simd4>(a, b, &bytes),
                ops::<Scalar4>(a, b, &bytes),
                "a={a:x?} b={b:x?}"
            );
        }
    }

    #[test]
    fn simd_compress_matches_scalar4_rows() {
        // Counters around each 32-bit carry, both flags, random states and blocks.
        let mut rng = Rng::new(53);
        let mut counters = vec![0, 64, (1 << 32) - 64, (1 << 32) - 1, 1 << 32, u64::MAX - 63, u64::MAX];
        counters.extend((0..500).map(|_| rng.next_u64()));
        for t in counters {
            for last in [false, true] {
                let h: [u32; 8] = std::array::from_fn(|_| rng.next_u32());
                let m: [u32; 16] = std::array::from_fn(|_| rng.next_u32());
                let (mut got, mut want) = (h, h);
                compress_simd(&mut got, &m, t, last);
                compress::<Scalar4>(&mut want, &m, t, last);
                assert_eq!(got, want, "t={t} last={last}");
            }
        }
    }
}
