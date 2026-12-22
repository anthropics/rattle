







        (p, weight) = (p * 2.1, weight * 0.68);
        p = askew(p);
        sum += weight * noise(p);
    (scramble(n) as i64 >> 40) as f64 / 8388608.0
    floor(p.x) + ROW * floor(p.y) + SHEET * floor(p.z)
    for _ in 0..layers {
    let (mut sum, mut weight) = (0.0, 0.7);
    smooth(p, ROW, SHEET, |n| wobble(n))
    sum
    v(wobble(3 * n), wobble(3 * n + 1), wobble(3 * n + 2))
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The hall's own noise.
/// A hash from -1 to 1.
/// A number for the unit cube that p is in.
/// From -1 to 1.
/// Layers of noise, each finer and fainter than the last, and askew to it.
const ROW: i64 = 100_003;
const SHEET: i64 = 10_000_000_019;
pub fn cell(p: V) -> i64 {
pub fn cloud(mut p: V, layers: u32) -> f64 {
pub fn jitter(n: i64) -> V {
pub fn noise(p: V) -> f64 {
pub fn wobble(n: i64) -> f64 {
use crate::tools::curves::floor;
use crate::tools::random::{scramble, smooth};
use crate::tools::vector::{V, askew, v};
}
}
}
}
}
