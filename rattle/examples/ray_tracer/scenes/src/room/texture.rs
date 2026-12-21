






        + 0.18 * noise(v(along / 70.0, across / 2.2, seed))
        + 0.22 * noise(v(along / 300.0, across / 24.0, seed + 9.0))
    0.6 * noise(q) + 0.4 * noise(p * (2.3 / size)) + 0.3 * noise(q * 5.1) + 0.2 * noise(q * 11.7)
    1.16 - 0.34 * wrap(rings, 1.0)
    2.0 * smooth(p, ROW, 7919 * ROW, |n| hash(n + 77)) - 1.0
    hash(a as i64 + ROW * b as i64 + 77)
    let q = v(0.8 * p.x + 0.6 * p.y, 0.8 * p.y - 0.6 * p.x, p.z) * (1.0 / size);
    let rings = across / 11.0 + 2.6 * noise(v(along / 330.0, across / 55.0, seed));
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The room's own noise.
/// A hash from 0 to 1, which is the same throughout each unit square.
/// Blotches of this size and smaller.
/// From -1 to 1.
/// How bright wood is.
const ROW: i64 = 1_000_003;
pub fn grain(along: f64, across: f64, seed: f64) -> f64 {
pub fn mottle(p: V, size: f64) -> f64 {
pub fn noise(p: V) -> f64 {
pub fn speck(a: f64, b: f64) -> f64 {
use crate::tools::curves::wrap;
use crate::tools::random::{hash, smooth};
use crate::tools::vector::{V, v};
}
}
}
}
