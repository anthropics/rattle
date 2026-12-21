// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Maps and sets of words, hashed by multiplication.

use std::hash::{BuildHasher, BuildHasherDefault, Hasher};

pub type Map<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Words>>;
pub type Set<K> = std::collections::HashSet<K, BuildHasherDefault<Words>>;

#[derive(Default)]
pub struct Words(u64);

impl Hasher for Words {
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u64(b.into()));
    }
    fn write_u32(&mut self, w: u32) {
        self.write_u64(w.into());
    }
    fn write_usize(&mut self, w: usize) {
