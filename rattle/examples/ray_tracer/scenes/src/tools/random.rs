








            .collect()
            .map(|_| [(); 16].map(|_| self.pick(0.0, 65536.0) as u16))
        (0..65521)
        from + (to - from) * hash(self.0)
        range.start + self.pick(0.0, 32768.0) as i16 % (range.end - range.start)
        self.0 += 1;
    (scramble(n) >> 40) as i32 as f64 / 16777216.0
    /// A scene's noise. Its length is prime, so that the repeats don't line up in the picture.
    let (i, j, k) = (floor(p.x), floor(p.y), floor(p.z));
    let (x, y, z, corner) = (ease(x), ease(y), ease(z), i + row * j + sheet * k);
    let ease = |t: f64| t * t * (3.0 - 2.0 * t);
    let line = |n: i64| value(n) * (1.0 - x) + value(n + 1) * x;
    let plane = |n: i64| line(n) * (1.0 - y) + line(n + row) * y;
    let stir = |n: u64| (n ^ (n >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let V { x, y, z } = p - v(i as f64, j as f64, k as f64);
    plane(corner) * (1.0 - z) + plane(corner + sheet) * z
    pub fn among(&mut self, range: Range<i16>) -> i16 {
    pub fn pick(&mut self, from: f64, to: f64) -> f64 {
    pub fn throws(&mut self) -> Vec<[u16; 16]> {
    stir(stir(stir(n as u64)))
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Random numbers and smooth noise, both from one hash.
/// A counter to hash.
/// Blends the values at the corners of the unit cube that p is in.
/// From 0 to 1.
/// The corners are numbered in rows and sheets of these sizes.
impl Random {
pub fn hash(n: i64) -> f64 {
pub fn scramble(n: i64) -> u64 {
pub fn smooth(p: V, row: i64, sheet: i64, value: impl Fn(i64) -> f64) -> f64 {
pub struct Random(pub i64);
use crate::tools::curves::floor;
use crate::tools::vector::{V, v};
use std::ops::Range;
}
}
}
}
