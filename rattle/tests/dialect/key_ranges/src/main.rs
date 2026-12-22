





    assert!(count(&set, (Excluded(&1), Unbounded)) == 1 && count(&set, (Included(1), Included(5))) == 2);
    assert!(count(&set, 2..) == 1 && count(&set, ..) == 2 && count(&set, &1..) == 2);
    assert!(list == [3]);
    assert!(map.range(&high..).count() == 1 && map.range(..&low).count() == 0);
    assert!(map.range(&low..&high).count() == 1 && map.range(&low..=&high).count() == 2);
    assert!(map.range(..=&low).count() == 1);
    let (low, high) = ((1, 'a'), (3, 'c'));
    let (mut list, start, end) = (vec![1, 2, 3], 0, 2);
    let map = BTreeMap::from([((1, 'a'), 1), ((3, 'c'), 2)]);
    let set = BTreeSet::from([1, 5]);
    list.drain(&start..&end);
    set.range(range).count()
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An ordered map or set takes any range of keys, or of references to them.
fn count(set: &BTreeSet<u8>, range: impl RangeBounds<u8>) -> usize {
fn main() {
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::ops::RangeBounds;
}
}
