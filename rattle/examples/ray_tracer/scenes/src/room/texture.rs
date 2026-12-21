// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The room's own noise.

use crate::tools::curves::wrap;
use crate::tools::random::{hash, smooth};
use crate::tools::vector::{V, v};

const ROW: i64 = 1_000_003;

/// A hash from 0 to 1, which is the same throughout each unit square.
pub fn speck(a: f64, b: f64) -> f64 {
    hash(a as i64 + ROW * b as i64 + 77)
}

/// From -1 to 1.
