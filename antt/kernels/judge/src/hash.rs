






        bytes.iter().for_each(|&b| self.write_u64(b.into()));
        self.0 = (self.0.rotate_left(26) ^ w).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0.rotate_left(26)
        self.write_u64(w as u64);
        self.write_u64(w.into());
    (h ^ h >> 32).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    fn finish(&self) -> u64 {
    fn write(&mut self, bytes: &[u8]) {
    fn write_u32(&mut self, w: u32) {
    fn write_u64(&mut self, w: u64) {
    fn write_usize(&mut self, w: usize) {
    let state = std::hash::RandomState::new();
    std::array::from_fn(|k| state.hash_one(k) | 1)
    }
    }
    }
    }
    }
#[derive(Default)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Maps and sets of words, hashed by multiplication.
/// Odd multipliers that no text can know, for a table whose keys a text may choose.
/// One round more, so that keys in a progression do not lie in runs.
impl Hasher for Words {
pub fn drawn<const N: usize>() -> [u64; N] {
pub fn spread(h: u64) -> u64 {
pub struct Words(u64);
pub type Map<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Words>>;
pub type Set<K> = std::collections::HashSet<K, BuildHasherDefault<Words>>;
use std::hash::{BuildHasher, BuildHasherDefault, Hasher};
}
}
}
