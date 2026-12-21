// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ranges whose ends are borrowed.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound::{Excluded, Unbounded};
use std::ops::RangeBounds;
use std::rc::Rc;

fn within<K: Ord, R: RangeBounds<K>>(keys: &BTreeSet<K>, range: R) -> usize {
    keys.range(range).count()
}

fn counts<K: Ord>(keys: &BTreeSet<K>, low: &K, high: &K) -> [usize; 3] {
    [
        keys.range(..).count(),
        keys.range(low..high).count(),
