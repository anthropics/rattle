// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The reduction of a lattice's basis by Lenstra, Lenstra and Lovász, with the lengths in floating point as by Schnorr and Euchner.
//!
//! The basis itself is exact, so rounding can only make the result less reduced. Sums, products and quotients of `f64` are
//! rounded alike on every machine.

use super::tableau::{Go, Work};
use crate::int::Int;

/// How often a vector is shortened again before it is taken as it is.
const ROUNDS: u32 = 40;

fn power(e: i64) -> f64 {
    f64::from_bits(((1023 + e.clamp(-1000, 1000)) as u64) << 52)
}

/// About `a / widths`, as numbers near 1 at most and a power of 2 by which all are to be multiplied.
fn scaled(a: &[Int], widths: &[Int]) -> (Vec<f64>, i64) {
    let top = |n: &Int| {
        let cut = n.bits().saturating_sub(62);
        (
            n.shr(cut).to_i128().expect("62 bits") as f64,
            i64::from(cut),
        )
    };
    let all = a.iter().zip(widths);
    let size = |(a, w): (&Int, &Int)| i64::from(a.bits()) - i64::from(w.bits());
    let most = all.clone().filter(|it| !it.0.is_zero()).map(size).max();
    let most = most.expect("a vector of a basis");
    let ratio = |(a, w)| {
        let ((m, e), (n, f)) = (top(a), top(w));
        m / n * power(e - f - most) * f64::from(a.signum())
    };
    (all.map(ratio).collect(), most)
}

/// A whole number near `x·2^e`, and the same over `2^e`.
fn nearest(x: f64, e: i64) -> (Int, f64) {
    let cut = ((x.to_bits() >> 52 & 0x7ff) as i64 - 1023 + e - 60).max(0);
    let top = (x * power(e - cut)).round();
    (
        &Int::from(top as i128) * &Int::pow2(cut as u32),
        top * power(cut - e),
    )
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).fold(0.0, |sum, (a, b)| sum + a * b)
}

fn add(all: &mut [Vec<Int>], to: usize, q: &Int, from: usize, work: &mut Work) -> Go {
    for j in 0..all[to].len() {
        if !all[from][j].is_zero() {
            all[to][j] = &all[to][j] + &work.times(q, &all[from][j])?;
        }
    }
    work.pay(all[to].len() as u64)
}
