// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An ordered map or set takes any range of keys, or of references to them.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::ops::RangeBounds;

fn count(set: &BTreeSet<u8>, range: impl RangeBounds<u8>) -> usize {
    set.range(range).count()
}

fn main() {
