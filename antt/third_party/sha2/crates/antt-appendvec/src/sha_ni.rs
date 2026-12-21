// Modified by Anthropic, 2026-12-15
// See NOTICE.md for its origin and license.

//! SHA-256's compression function (FIPS 180-4, section 6.2.2), computed with the CPU's own SHA instructions where it has
//! them. antt-text's `hash.rs` offers its whole blocks here first. `hash.rs` keeps its portable code for a CPU that has
//! no such instructions, and its tests compare the two. Both compute the same function, so the digests are the same
//! and only the time differs.
//!
//! This module is in this crate because it needs one `unsafe` block, the call in [`compress`], and antt-text, which
//! calls it, forbids `unsafe`. It has nothing to do with the vectors beside it. Only x86-64 is served: ARM has such
//! instructions too, and gets the portable code until somebody can test them.

/// Update `state`, the hash value H0 to H7 of FIPS 180-4, with each of `blocks` in turn. `false`: this CPU has no
/// instructions for it, and `state` is as it was.
#[cfg(target_arch = "x86_64")]
pub fn compress(state: &mut [u32; 8], blocks: &[[u8; 64]]) -> bool {
    use std::arch::is_x86_feature_detected as has;
    if !(has!("sha") && has!("sse2") && has!("ssse3") && has!("sse4.1")) {
        return false;
    }
    // SAFETY: `by_sha_ni` is a safe function but for the four CPU features that it is compiled for, and the test at the top
    // of this function has found that this CPU has all four.
    unsafe { by_sha_ni(state, blocks) };
    true
}

/// [`compress`] where there is no code for the CPU's instructions.
#[cfg(not(target_arch = "x86_64"))]
pub fn compress(_: &mut [u32; 8], _: &[[u8; 64]]) -> bool {
    false
}

/// The 64 round constants of FIPS 180-4, section 4.2.2.
#[cfg(target_arch = "x86_64")]
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// It follows Intel's paper "Intel SHA Extensions" (Gulley and others, 2013). A vector holds four 32-bit words; below,
/// "(p, q, r, s)" names them from the highest lane down, as `_mm_set_epi32` takes them. No raw pointer is used: vectors are
/// made from integers and taken apart into integers.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
fn by_sha_ni(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
    use std::arch::x86_64::{
        _mm_add_epi32, _mm_alignr_epi8, _mm_extract_epi32, _mm_set_epi32, _mm_set_epi64x,
        _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32, _mm_shuffle_epi8,
        _mm_shuffle_epi32,
    };
    // Macros, not closures or `map`: around a call the compiler may use a 256-bit register, which makes the SHA
    // instructions many times slower on some CPUs.
    macro_rules! vector {
        ($p:expr, $q:expr, $r:expr, $s:expr) => {
            _mm_set_epi32(
                $p.cast_signed(),
                $q.cast_signed(),
                $r.cast_signed(),
                $s.cast_signed(),
            )
        };
    }
    // `sha256rnds2` wants the state as (a, b, e, f) and (c, d, g, h)
    let [a, b, c, d, e, f, g, h] = *state;
    let mut abef = vector!(a, b, e, f);
    let mut cdgh = vector!(c, d, g, h);
    // (for `_mm_shuffle_epi8`: reverse the four bytes of each word. A block's words are big-endian, a lane little-endian)
    let reverse = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b, 0x0405_0607_0001_0203);
    for block in blocks {
        let (abef_before, cdgh_before) = (abef, cdgh);
        let (eights, _) = block.as_chunks::<8>();
        // the last sixteen words of the message schedule, four to a vector, the earliest word in the lowest lane
        macro_rules! words {
            ($i:expr) => {{
                let (low, high) = (eights[2 * $i], eights[2 * $i + 1]);
                let bytes = _mm_set_epi64x(i64::from_le_bytes(high), i64::from_le_bytes(low));
                _mm_shuffle_epi8(bytes, reverse)
            }};
        }
        let (mut w0, mut w1, mut w2, mut w3) = (words!(0), words!(1), words!(2), words!(3));
        // rounds 4i to 4i + 3, whose words of the schedule are `w`
        macro_rules! four_rounds {
            ($i:expr, $w:expr) => {
                let at = 4 * $i;
                let wk = _mm_add_epi32($w, vector!(K[at + 3], K[at + 2], K[at + 1], K[at]));
                // Two rounds by the two low words of the third argument. The result is the new (a, b, e, f), and the old one is the
                // new (c, d, g, h). So after the two each variable holds again what its name says
                cdgh = _mm_sha256rnds2_epu32(cdgh, abef, wk);
                abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32(wk, 0b00_00_11_10));
            };
        }
        // the next four words after the sixteen given: W(t) = σ1(W(t-2)) + W(t-7) + σ0(W(t-15)) + W(t-16)
        macro_rules! next {
            ($w16:expr, $w12:expr, $w8:expr, $w4:expr) => {{
                let with_s0 = _mm_sha256msg1_epu32($w16, $w12);
                let w7 = _mm_alignr_epi8($w4, $w8, 4);
                _mm_sha256msg2_epu32(_mm_add_epi32(with_s0, w7), $w4)
            }};
