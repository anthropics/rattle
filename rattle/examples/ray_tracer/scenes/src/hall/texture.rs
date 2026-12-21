// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The hall's own noise.

use crate::tools::curves::floor;
use crate::tools::random::{scramble, smooth};
use crate::tools::vector::{V, askew, v};

const ROW: i64 = 100_003;
const SHEET: i64 = 10_000_000_019;

/// A hash from -1 to 1.
pub fn wobble(n: i64) -> f64 {
    (scramble(n) as i64 >> 40) as f64 / 8388608.0
}

pub fn jitter(n: i64) -> V {
    v(wobble(3 * n), wobble(3 * n + 1), wobble(3 * n + 2))
}

