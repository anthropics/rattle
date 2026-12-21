// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! XXH64, the checksum that guards a cached file's BYTES against damage (a flipped bit, an edit by hand). It is Yann Collet's xxHash, the 64-bit variant with seed 0, as its specification gives it
//! (<https://github.com/Cyan4973/xxHash/blob/dev/doc/xxhash_spec.md>). It is no cryptographic hash: whoever wants two files
//! with one sum can make them. Forged files are outside antt's threat model. A source's hash, a
//! module's content hash and the kernel items' content hashes are SHA-256. An author can also make two TEXTS whose honest files have
//! one sum, so equal sums never show that two things are the same.

const P1: u64 = 0x9E37_79B1_85EB_CA87;
const P2: u64 = 0xC2B2_AE3D_27D4_EB4F;
const P3: u64 = 0x1656_67B1_9E37_79F9;
const P4: u64 = 0x85EB_CA77_C2B2_AE63;
const P5: u64 = 0x27D4_EB2F_1656_67C5;

/// The sum of the bytes given so far, in pieces of any length ([`Xxh64::update`]).
pub struct Xxh64 {
    lanes: [u64; 4],
    /// the bytes given since the last whole stripe of 32: the first `held` of these
    tail: [u8; 32],
    held: usize,
    total: u64,
}

fn round(lane: u64, input: u64) -> u64 {
    lane.wrapping_add(input.wrapping_mul(P2))
        .rotate_left(31)
        .wrapping_mul(P1)
}

fn word(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().expect("eight bytes"))
}

impl Xxh64 {
    pub fn new() -> Xxh64 {
        Xxh64 {
            lanes: [P1.wrapping_add(P2), P2, 0, 0u64.wrapping_sub(P1)],
            tail: [0; 32],
            held: 0,
            total: 0,
        }
    }

    fn stripe(lanes: &mut [u64; 4], stripe: &[u8]) {
        for (lane, input) in lanes.iter_mut().zip(stripe.as_chunks::<8>().0) {
            *lane = round(*lane, word(input));
        }
    }

    pub fn update(&mut self, mut bytes: &[u8]) {
        self.total = self.total.wrapping_add(bytes.len() as u64);
        if self.held > 0 {
            let take = bytes.len().min(32 - self.held);
            self.tail[self.held..self.held + take].copy_from_slice(&bytes[..take]);
            (self.held, bytes) = (self.held + take, &bytes[take..]);
            if self.held < 32 {
                return;
            }
            Xxh64::stripe(&mut self.lanes, &self.tail);
            self.held = 0;
        }
        let (stripes, rest) = bytes.as_chunks::<32>();
        for stripe in stripes {
            Xxh64::stripe(&mut self.lanes, stripe);
        }
        self.tail[..rest.len()].copy_from_slice(rest);
        self.held = rest.len();
    }

    pub fn finish(self) -> u64 {
        let [a, b, c, d] = self.lanes;
        let mut h = match self.total >= 32 {
            true => {
                let mixed = (a.rotate_left(1))
                    .wrapping_add(b.rotate_left(7))
                    .wrapping_add(c.rotate_left(12))
                    .wrapping_add(d.rotate_left(18));
                self.lanes.iter().fold(mixed, |h, &lane| {
                    (h ^ round(0, lane)).wrapping_mul(P1).wrapping_add(P4)
                })
            }
            false => P5,
        };
        h = h.wrapping_add(self.total);
        let mut rest = &self.tail[..self.held];
        while rest.len() >= 8 {
