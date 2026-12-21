




        (p, weight) = (p * 2.2, weight * 0.62);
        p = askew(p);
        sum += weight * noise(p);
    (cloud(p, 2).powi(2) + 0.004).sqrt()
    2.0 * smooth(p + v(9000.3, 9000.6, 9000.1), 1 << 16, 1 << 32, |n| hash(n)) - 1.0
    for _ in 0..layers {
    let (mut sum, mut weight) = (0.0, 0.7);
    sum
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The desk's own noise.
/// From -1 to 1.
/// Layers of noise, each finer and fainter than the last, and askew to it.
/// Noise with round ridges and sharp valleys, from 0 to 1.
pub fn cloud(mut p: V, layers: u32) -> f64 {
pub fn crease(p: V) -> f64 {
pub fn noise(p: V) -> f64 {
use crate::tools::random::{hash, smooth};
use crate::tools::vector::{V, askew, v};
}
}
}
