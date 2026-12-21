// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Random numbers and smooth noise, both from one hash.

use crate::tools::curves::floor;
use crate::tools::vector::{V, v};
use std::ops::Range;

pub fn scramble(n: i64) -> u64 {
    let stir = |n: u64| (n ^ (n >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    stir(stir(stir(n as u64)))
}

/// From 0 to 1.
pub fn hash(n: i64) -> f64 {
    (scramble(n) >> 40) as i32 as f64 / 16777216.0
}

/// A counter to hash.
pub struct Random(pub i64);

impl Random {
    pub fn pick(&mut self, from: f64, to: f64) -> f64 {
        self.0 += 1;
        from + (to - from) * hash(self.0)
