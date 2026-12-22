









                    None => return eprintln!("this CPU has no SHA instructions: nothing compared"),
                    Some(found) => assert_eq!(found, expected, "{} bytes", message.len()),
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
                "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
                $p.cast_signed(),
                $q.cast_signed(),
                $r.cast_signed(),
                $s.cast_signed(),
                // new (c, d, g, h). So after the two each variable holds again what its name says
                // Two rounds by the two low words of the third argument. The result is the new (a, b, e, f), and the old one is the
                _mm_sha256msg2_epu32(_mm_add_epi32(with_s0, w7), $w4)
                _mm_shuffle_epi8(bytes, reverse)
                abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32(wk, 0b00_00_11_10));
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
                cdgh = _mm_sha256rnds2_epu32(cdgh, abef, wk);
                let (low, high) = (eights[2 * $i], eights[2 * $i + 1]);
                let at = 4 * $i;
                let bytes = _mm_set_epi64x(i64::from_le_bytes(high), i64::from_le_bytes(low));
                let w7 = _mm_alignr_epi8($w4, $w8, 4);
                let with_s0 = _mm_sha256msg1_epu32($w16, $w12);
                let wk = _mm_add_epi32($w, vector!(K[at + 3], K[at + 2], K[at + 1], K[at]));
                match digest(message, at_once) {
                return None;
                }
            (
            (
            ($i:expr) => {{
            ($i:expr, $w:expr) => {
            ($w16:expr, $w12:expr, $w8:expr, $w4:expr) => {{
            (&million, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"),
            (b"", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
            (b"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
            )
            ),
            ),
            0x5be0cd19,
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
            _mm_set_epi32(
            for at_once in [1, 3, 1 << 20] {
            four_rounds!(4 * sixteen + 1, w1);
            four_rounds!(4 * sixteen + 2, w2);
            four_rounds!(4 * sixteen + 3, w3);
            four_rounds!(4 * sixteen, w0);
            if !compress(&mut state, blocks) {
            padded.push(0);
            w0 = next!(w0, w1, w2, w3);
            w1 = next!(w1, w2, w3, w0);
            w2 = next!(w2, w3, w0, w1);
            w3 = next!(w3, w0, w1, w2);
            }
            }
            };
            }};
            }};
        ($p:expr, $q:expr, $r:expr, $s:expr) => {
        // (Miri would take minutes over the last. The two before it show it two blocks in a call)
        // rounds 4i to 4i + 3, whose words of the schedule are `w`
        // the last sixteen words of the message schedule, four to a vector, the earliest word in the lowest lane
        // the next four words after the sixteen given: W(t) = σ1(W(t-2)) + W(t-7) + σ0(W(t-15)) + W(t-16)
        ];
        ];
        _mm_add_epi32, _mm_alignr_epi8, _mm_extract_epi32, _mm_set_epi32, _mm_set_epi64x,
        _mm_extract_epi32(abef, 0).cast_unsigned(),
        _mm_extract_epi32(abef, 1).cast_unsigned(),
        _mm_extract_epi32(abef, 2).cast_unsigned(),
        _mm_extract_epi32(abef, 3).cast_unsigned(),
        _mm_extract_epi32(cdgh, 0).cast_unsigned(),
        _mm_extract_epi32(cdgh, 1).cast_unsigned(),
        _mm_extract_epi32(cdgh, 2).cast_unsigned(),
        _mm_extract_epi32(cdgh, 3).cast_unsigned(),
        _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32, _mm_shuffle_epi8,
        _mm_shuffle_epi32,
        abef = _mm_add_epi32(abef, abef_before);
        assert_eq!(compress(&mut [0; 8], &[]), has_all);
        assert_eq!(state, [1, 2, 3, 4, 5, 6, 7, 8]);
        cdgh = _mm_add_epi32(cdgh, cdgh_before);
        compress(&mut state, &[]);
        for &(message, expected) in vectors {
        for blocks in padded.as_chunks::<64>().0.chunks(at_once) {
        for sixteen in 1..4 {
        four_rounds!(0, w0);
        four_rounds!(1, w1);
        four_rounds!(2, w2);
        four_rounds!(3, w3);
        let (abef_before, cdgh_before) = (abef, cdgh);
        let (eights, _) = block.as_chunks::<8>();
        let (mut w0, mut w1, mut w2, mut w3) = (words!(0), words!(1), words!(2), words!(3));
        let has_all = has!("sha") && has!("sse2") && has!("ssse3") && has!("sse4.1");
        let million = vec![b'a'; 1_000_000];
        let mut padded = message.to_vec();
        let mut state = [1, 2, 3, 4, 5, 6, 7, 8];
        let mut state: [u32; 8] = [
        let vectors = &vectors[..if cfg!(miri) { 4 } else { 5 }];
        let vectors: [(&[u8], &str); 5] = [
        macro_rules! four_rounds {
        macro_rules! next {
        macro_rules! words {
        padded.extend((message.len() as u64 * 8).to_be_bytes());
        padded.push(0x80);
        return false;
        Some(state.iter().map(|w| format!("{w:08x}")).collect())
        use std::arch::is_x86_feature_detected as has;
        while padded.len() % 64 != 56 {
        }
        }
        }
        }
        }
        }
        }
        };
    #[cfg(target_arch = "x86_64")]
    #[test]
    #[test]
    #[test]
    *state = [
    // (for `_mm_shuffle_epi8`: reverse the four bytes of each word. A block's words are big-endian, a lane little-endian)
    // `sha256rnds2` wants the state as (a, b, e, f) and (c, d, g, h)
    // instructions many times slower on some CPUs.
    // Macros, not closures or `map`: around a call the compiler may use a 256-bit register, which makes the SHA
    // of this function has found that this CPU has all four.
    // SAFETY: `by_sha_ni` is a safe function but for the four CPU features that it is compiled for, and the test at the top
    /// A CPU that has the four features is used. (Without this, nothing but a clock would notice [`compress`] always
    /// CPU has no instructions for it. The blocks are handed over `at_once` at a time.
    /// many at a time. On a CPU without the instructions nothing is compared (`--nocapture` shows a line that says so).
    /// No block: the state is as it was, whatever the CPU.
    /// saying no: the portable code gives the same digests.)
    /// The digest of `message` by [`compress`], in hexadecimal, with the padding of FIPS 180-4 made here; `None` where the
    /// The example vectors of FIPS 180-4 and NIST's CSRC: of one block, of two, and of 15,626; handed over one at a time and
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    ];
    false
    fn a_cpu_that_has_the_instructions_is_used() {
    fn digest(message: &[u8], at_once: usize) -> Option<String> {
    fn nist_vectors() {
    fn no_block_changes_nothing() {
    for block in blocks {
    if !(has!("sha") && has!("sse2") && has!("ssse3") && has!("sse4.1")) {
    let [a, b, c, d, e, f, g, h] = *state;
    let mut abef = vector!(a, b, e, f);
    let mut cdgh = vector!(c, d, g, h);
    let reverse = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b, 0x0405_0607_0001_0203);
    macro_rules! vector {
    true
    unsafe { by_sha_ni(state, blocks) };
    use std::arch::is_x86_feature_detected as has;
    use std::arch::x86_64::{
    use super::compress;
    }
    }
    }
    }
    }
    }
    }
    };
#[cfg(not(target_arch = "x86_64"))]
#[cfg(target_arch = "x86_64")]
#[cfg(target_arch = "x86_64")]
#[cfg(target_arch = "x86_64")]
#[cfg(test)]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
// Modified by Anthropic, 2026-12-15
// See NOTICE.md for its origin and license.
//!
//! and only the time differs.
//! calls it, forbids `unsafe`. It has nothing to do with the vectors beside it. Only x86-64 is served: ARM has such
//! instructions too, and gets the portable code until somebody can test them.
//! no such instructions, and its tests compare the two. Both compute the same function, so the digests are the same
//! SHA-256's compression function (FIPS 180-4, section 6.2.2), computed with the CPU's own SHA instructions where it has
//! them. antt-text's `hash.rs` offers its whole blocks here first. `hash.rs` keeps its portable code for a CPU that has
//! This module is in this crate because it needs one `unsafe` block, the call in [`compress`], and antt-text, which
/// "(p, q, r, s)" names them from the highest lane down, as `_mm_set_epi32` takes them. No raw pointer is used: vectors are
/// [`compress`] where there is no code for the CPU's instructions.
/// instructions for it, and `state` is as it was.
/// It follows Intel's paper "Intel SHA Extensions" (Gulley and others, 2013). A vector holds four 32-bit words; below,
/// made from integers and taken apart into integers.
/// The 64 round constants of FIPS 180-4, section 4.2.2.
/// Update `state`, the hash value H0 to H7 of FIPS 180-4, with each of `blocks` in turn. `false`: this CPU has no
];
const K: [u32; 64] = [
fn by_sha_ni(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
mod tests {
pub fn compress(_: &mut [u32; 8], _: &[[u8; 64]]) -> bool {
pub fn compress(state: &mut [u32; 8], blocks: &[[u8; 64]]) -> bool {
}
}
}
}
