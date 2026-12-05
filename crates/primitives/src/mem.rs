//! Bulk copies that stay cheap in the wasm32 PVM.
//!
//! Rust's wasm32 target lowers `memcpy` to the bulk-memory `memory.copy` instruction, which the
//! Tezos smart-rollup PVM charges 48 ticks a byte, against 6 ticks for any other instruction.
//! On wasm32 these copies run a loop of 16-byte vector loads and stores instead, about 2 ticks a
//! byte; elsewhere they are the plain slice copies.

/// `dst.copy_from_slice(src)`.
///
/// # Panics
///
/// If the lengths differ.
#[inline]
pub fn copy_slice<T: Copy>(dst: &mut [T], src: &[T]) {
    assert_eq!(dst.len(), src.len(), "copy between slices of different lengths");
    #[cfg(target_arch = "wasm32")]
    // SAFETY: both slices hold `size_of_val(src)` bytes, a `&mut` slice cannot overlap a shared
    // one, and `T: Copy` values are moved by their bytes.
    unsafe {
        copy_bytes(dst.as_mut_ptr().cast(), src.as_ptr().cast(), size_of_val(src));
    }
    #[cfg(not(target_arch = "wasm32"))]
    dst.copy_from_slice(src);
}

/// `src.to_vec()`.
#[inline]
pub fn to_vec<T: Copy>(src: &[T]) -> Vec<T> {
    let mut out: Vec<T> = Vec::with_capacity(src.len());
    #[cfg(target_arch = "wasm32")]
    // SAFETY: `out` has room for `src.len()` elements, which the copy initializes before the
    // length is set; the buffers are distinct.
    unsafe {
        copy_bytes(out.as_mut_ptr().cast(), src.as_ptr().cast(), size_of_val(src));
        out.set_len(src.len());
    }
    #[cfg(not(target_arch = "wasm32"))]
    out.extend_from_slice(src);
    out
}

/// `dst.extend_from_slice(src)`.
#[inline]
pub fn extend_from_slice<T: Copy>(dst: &mut Vec<T>, src: &[T]) {
    dst.reserve(src.len());
    #[cfg(target_arch = "wasm32")]
    // SAFETY: the reserve leaves room for `src.len()` more elements, which the copy initializes
    // before the length grows; `src` cannot alias `dst`'s spare capacity.
    unsafe {
        let len = dst.len();
        copy_bytes(dst.as_mut_ptr().add(len).cast(), src.as_ptr().cast(), size_of_val(src));
        dst.set_len(len + src.len());
    }
    #[cfg(not(target_arch = "wasm32"))]
    dst.extend_from_slice(src);
}

/// `dst.extend(std::iter::repeat_n(value, n))`, element by element: as a `memset` this would be
/// `memory.fill` on wasm32, 42 PVM ticks a byte.
#[inline]
pub fn extend_filled<T: Copy>(dst: &mut Vec<T>, value: T, n: usize) {
    dst.reserve(n);
    for _ in 0..n {
        dst.push(value);
        // Keep LLVM from folding the loop into `memset`.
        #[cfg(target_arch = "wasm32")]
        core::hint::black_box(());
    }
}

/// Copy `n` bytes from `src` to `dst`, as [`core::ptr::copy_nonoverlapping`]; on wasm32 with
/// vector loads and stores rather than `memory.copy`.
///
/// # Safety
///
/// As [`core::ptr::copy_nonoverlapping`] on bytes: `src` valid for reads and `dst` for writes of
/// `n` bytes, not overlapping.
#[cfg_attr(
    not(target_arch = "wasm32"),
    expect(clippy::missing_const_for_fn, reason = "The wasm32 copy loop is not const.")
)]
#[inline]
pub unsafe fn copy_nonoverlapping(dst: *mut u8, src: *const u8, n: usize) {
    #[cfg(target_arch = "wasm32")]
    // SAFETY: forwarded from the caller.
    unsafe {
        copy_bytes(dst, src, n);
    }
    #[cfg(not(target_arch = "wasm32"))]
    // SAFETY: forwarded from the caller.
    unsafe {
        core::ptr::copy_nonoverlapping(src, dst, n);
    }
}

/// Copy `n` bytes from `src` to `dst` with 16-byte vector loads and stores.
///
/// # Safety
///
/// `src` must be valid for reads and `dst` for writes of `n` bytes, and they must not overlap.
#[cfg(target_arch = "wasm32")]
#[target_feature(enable = "simd128")]
unsafe fn copy_bytes(dst: *mut u8, src: *const u8, n: usize) {
    use core::arch::wasm32::{v128, v128_load, v128_store};
    let (mut d, mut s, mut n) = (dst, src, n);
    // SAFETY (all blocks): every access stays inside the `n` bytes the caller guarantees.
    while n >= 64 {
        unsafe {
            let a = v128_load(s.cast::<v128>());
            let b = v128_load(s.add(16).cast::<v128>());
            let c = v128_load(s.add(32).cast::<v128>());
            let e = v128_load(s.add(48).cast::<v128>());
            v128_store(d.cast::<v128>(), a);
            v128_store(d.add(16).cast::<v128>(), b);
            v128_store(d.add(32).cast::<v128>(), c);
            v128_store(d.add(48).cast::<v128>(), e);
            s = s.add(64);
            d = d.add(64);
        }
        n -= 64;
        // Keep LLVM from folding the loop back into `memory.copy`.
        core::hint::black_box(());
    }
    while n >= 16 {
        unsafe { v128_store(d.cast::<v128>(), v128_load(s.cast::<v128>())) };
        // SAFETY: as above.
        unsafe {
            s = s.add(16);
            d = d.add(16);
        }
        n -= 16;
        core::hint::black_box(());
    }
    while n > 0 {
        // SAFETY: as above.
        unsafe {
            d.write(s.read());
            s = s.add(1);
            d = d.add(1);
        }
        n -= 1;
        core::hint::black_box(());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn copies_match_slice_copies() {
        let src: Vec<u8> = (0..300u32).map(|i| (i * 7 + 1) as u8).collect();
        for n in [0usize, 1, 15, 16, 17, 63, 64, 65, 129, 300] {
            assert_eq!(to_vec(&src[..n]), src[..n].to_vec());
            let mut dst = vec![0u8; n];
            copy_slice(&mut dst, &src[..n]);
            assert_eq!(dst, src[..n]);
        }
        let words: Vec<u64> = (0..33).collect();
        assert_eq!(to_vec(&words), words);
        let mut v = vec![7u64, 8];
        extend_from_slice(&mut v, &words);
        extend_filled(&mut v, 9, 5);
        let want: Vec<u64> = [7, 8].into_iter().chain(0..33).chain([9; 5]).collect();
        assert_eq!(v, want);
        let mut dst = [0u8; 40];
        // SAFETY: both buffers hold 40 bytes.
        unsafe { copy_nonoverlapping(dst.as_mut_ptr(), src.as_ptr(), 40) };
        assert_eq!(dst[..], src[..40]);
    }

    /// Every length up to a few vector blocks, from and to every offset within a vector, and
    /// nothing written outside the destination: on wasm32 the `simd128` copy loop.
    #[test]
    fn copies_at_every_offset_and_length() {
        const GUARD: u8 = 0xA5;
        let src: Vec<u8> = (0..300u32).map(|i| (i * 131 + 7) as u8).collect();
        for so in 0..16 {
            for d in 0..16 {
                for n in 0..=200 {
                    let mut dst = vec![GUARD; 16 + 200 + 16];
                    // SAFETY: `src[so..so + n]` and `dst[d..d + n]` are in bounds and distinct.
                    unsafe { copy_nonoverlapping(dst.as_mut_ptr().add(d), src.as_ptr().add(so), n) };
                    assert_eq!(dst[d..d + n], src[so..so + n], "so={so} d={d} n={n}");
                    assert!(dst[..d].iter().all(|&b| b == GUARD), "below, so={so} d={d} n={n}");
                    assert!(dst[d + n..].iter().all(|&b| b == GUARD), "above, so={so} d={d} n={n}");
                }
            }
        }
        // The slice forms at odd element offsets, for elements of a few sizes.
        let words: Vec<u64> = (0..70u64).map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15)).collect();
        let halves: Vec<u32> = (0..70u32).map(|i| i.wrapping_mul(0x9E37_79B9)).collect();
        for o in 0..5 {
            for n in 0..60 {
                let mut dst = vec![0u64; n + 3];
                copy_slice(&mut dst[3..], &words[o..o + n]);
                assert_eq!(dst[3..], words[o..o + n]);
                assert_eq!(to_vec(&halves[o..o + n]), halves[o..o + n]);
                let mut v: Vec<u32> = halves[..o].to_vec();
                extend_from_slice(&mut v, &halves[o..o + n]);
                assert_eq!(v, halves[..o + n]);
            }
        }
    }
}
