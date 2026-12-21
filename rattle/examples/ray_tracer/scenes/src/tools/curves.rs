// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ramps, repeats and splines.

use crate::tools::vector::V;

/// From the start, and short of the end.
pub fn steps(from: f64, to: f64, step: f64) -> Vec<f64> {
    let count = ((to - from) / step).ceil() as i64;
    (0..count).map(|i| from + step * i as f64).collect()
}

pub fn hypot(a: f64, b: f64) -> f64 {
    (a * a + b * b).sqrt()
}

/// Quicker than the method, and right above minus a million.
pub fn floor(x: f64) -> i64 {
    (x + 1e6) as i64 - 1_000_000
}

/// How far x is past the last multiple of the period.
pub fn wrap(x: f64, period: f64) -> f64 {
    x - period * (x / period).floor()
}

/// The signed distance from the nearest multiple of the period.
pub fn offset(x: f64, period: f64) -> f64 {
    x - period * floor(x / period + 0.5) as f64
}

pub fn zigzag(x: f64, period: f64) -> f64 {
    offset(x, period).abs()
}

