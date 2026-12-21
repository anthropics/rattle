// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! These go by `<`, even where `cmp` disagrees.

use std::cmp::{Ordering, max_by_key, min_by_key};
use std::ops::RangeBounds;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd)]
struct Odd(u8);

impl Ord for Odd {
    fn cmp(&self, other: &Odd) -> Ordering {
        other.0.cmp(&self.0)
    }
}

