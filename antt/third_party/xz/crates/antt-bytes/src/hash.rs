// SPDX-License-Identifier: 0BSD
// The C code is based on the public domain SHA-256 code found from
// Crypto++ Library 5.5.1 released in 2007: https://www.cryptopp.com/
// A few minor tweaks have been made in liblzma.
// Authors:    Wei Dai
//             Lasse Collin
// Modified by Anthropic, 2026-12-15

//! SHA-256 (FIPS 180-4), with no third-party code, for the verdict-cache content hashes of
//! `antt_text::digest`.
//!
//! What it is for: the elaborator's cache keeps, with a verdict, a content hash of every interface that the check read and
//! every body it looked through (`docs/parallelism.md`), and takes the
//! verdict again only while every hash kept with it still matches, so a collision would be a
//! wrong verdict. Hence a 256-bit cryptographic hash over an explicit, injective encoding of terms
//! (`antt_text::digest` states the encoding).
//! (It is ≈ one page, checked against the NIST test vectors below.)
//!
//! This file's own code is plain and portable: no `unsafe` (the crate forbids it), no platform
//! intrinsics, no attempt at constant time (nothing secret is hashed). Its compression code serves a
//! CPU that has no SHA instructions. Where the CPU has them, whole blocks go to the code for them in
//! antt-appendvec (`Sha256::compress_all`). The tests below compare the two.

/// A SHA-256 digest.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Digest(pub [u8; 32]);

impl std::fmt::Debug for Digest {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.to_hex())
    }
}

impl Digest {
    pub fn to_hex(&self) -> String {
        let digit = |d: u8| char::from(b"0123456789abcdef"[usize::from(d)]);
        let mut hex = String::with_capacity(64);
        hex.extend(self.0.iter().flat_map(|b| [digit(b >> 4), digit(b & 15)]));
        hex
    }
}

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

const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// An incremental SHA-256 state: `update` with bytes, `finish` for the digest.
#[derive(Clone)]
pub struct Sha256 {
    h: [u32; 8],
    /// bytes not yet forming a whole 64-byte block
    buf: [u8; 64],
    buf_len: usize,
    /// total message length in bytes so far
    len: u64,
}

impl Default for Sha256 {
    fn default() -> Sha256 {
        Sha256::new()
    }
}

impl Sha256 {
    pub fn new() -> Sha256 {
        Sha256 {
            h: H0,
            buf: [0; 64],
            buf_len: 0,
            len: 0,
        }
    }

    #[inline]
    pub fn update(&mut self, mut data: &[u8]) {
        self.len = self.len.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                self.compress_all(&[block]);
                self.buf_len = 0;
            }
        }
        let (blocks, rest) = data.as_chunks::<64>();
        if !blocks.is_empty() {
            self.compress_all(blocks);
        }
        if !rest.is_empty() {
            self.buf[..rest.len()].copy_from_slice(rest);
            self.buf_len = rest.len();
        }
    }

    /// [`Sha256::compress`] for each of `blocks` in turn: by the CPU's SHA instructions if it has them, else by the code
    /// here. (`sha256_by_the_cpu` is named through `super` because antt-elab's build script and the kernel's tests compile this
    /// file by its path. The script cannot use this crate's dependencies, so it has a function of that name that always says no.)
    fn compress_all(&mut self, blocks: &[[u8; 64]]) {
        if !super::sha256_by_the_cpu(&mut self.h, blocks) {
            blocks.iter().for_each(|block| self.compress(block));
        }
    }

    pub fn finish(mut self) -> Digest {
        let bit_len = self.len.wrapping_mul(8);
        // padding: 0x80, zeros to 56 mod 64, then the 64-bit big-endian bit length
        let mut pad = [0u8; 72];
        pad[0] = 0x80;
        let pad_len = if self.buf_len < 56 {
            56 - self.buf_len
        } else {
            120 - self.buf_len
        };
        self.update_no_len(&pad[..pad_len]);
        self.update_no_len(&bit_len.to_be_bytes());
        let mut out = [0u8; 32];
        for (i, w) in self.h.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&w.to_be_bytes());
        }
        Digest(out)
    }

    /// `update` without counting the bytes toward the message length (for the padding).
    fn update_no_len(&mut self, data: &[u8]) {
        let len = self.len;
        self.update(data);
        self.len = len;
    }

    /// FIPS 180-4, 6.2.2, unrolled for speed: the eight working variables change their roles and are not moved, and only the newest sixteen words of the
    /// message schedule are kept. The rotations of each Σ and σ are nested: by 9, 11 and 2 in turn is by 22, 13 and 2.
    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 16];
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.h;
        macro_rules! round {
            ($a:ident $b:ident $c:ident $d:ident $e:ident $f:ident $g:ident $h:ident, $k:expr, $w:expr) => {
                let t1 = $h.wrapping_add($k).wrapping_add($w);
                let s1 = (($e.rotate_right(14) ^ $e).rotate_right(5) ^ $e).rotate_right(6);
                let t1 = t1.wrapping_add($g ^ ($e & ($f ^ $g))).wrapping_add(s1);
                $d = $d.wrapping_add(t1);
                let s0 = (($a.rotate_right(9) ^ $a).rotate_right(11) ^ $a).rotate_right(2);
                $h = (t1.wrapping_add(($a & $b) ^ ($c & ($a ^ $b)))).wrapping_add(s0);
            };
        }
        // rounds `t + j` to `t + j + 7`, with the words that `word` puts into the places `j` to `j + 7`
        macro_rules! eight {
            ($t:expr, $j:expr, $word:ident) => {
                round!(a b c d e f g h, K[$t + $j], $word!($j));
                round!(h a b c d e f g, K[$t + $j + 1], $word!($j + 1));
                round!(g h a b c d e f, K[$t + $j + 2], $word!($j + 2));
                round!(f g h a b c d e, K[$t + $j + 3], $word!($j + 3));
                round!(e f g h a b c d, K[$t + $j + 4], $word!($j + 4));
                round!(d e f g h a b c, K[$t + $j + 5], $word!($j + 5));
                round!(c d e f g h a b, K[$t + $j + 6], $word!($j + 6));
                round!(b c d e f g h a, K[$t + $j + 7], $word!($j + 7));
            };
        }
        macro_rules! read {
            ($j:expr) => {{
                w[$j] = u32::from_be_bytes(block.as_chunks::<4>().0[$j]);
                w[$j]
            }};
        }
        macro_rules! next {
            ($j:expr) => {{
                let (x, y) = (w[($j + 1) % 16], w[($j + 14) % 16]);
                w[$j] = (w[$j].wrapping_add(w[($j + 9) % 16]))
                    .wrapping_add((x.rotate_right(11) ^ x).rotate_right(7) ^ (x >> 3))
                    .wrapping_add((y.rotate_right(2) ^ y).rotate_right(17) ^ (y >> 10));
                w[$j]
            }};
        }
        eight!(0, 0, read);
        eight!(0, 8, read);
        for t in [16, 32, 48] {
            eight!(t, 0, next);
            eight!(t, 8, next);
        }
        for (x, y) in self.h.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *x = x.wrapping_add(y);
        }
    }

    /// One-shot.
    pub fn digest(data: &[u8]) -> Digest {
        let mut s = Sha256::new();
        s.update(data);
        s.finish()
