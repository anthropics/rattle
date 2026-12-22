






        .for_each(|(_, value)| *value += 1);
        keys.range((Excluded(low), Unbounded)).count(),
        keys.range(..).count(),
        keys.range(low..high).count(),
    [
    ]
    keys.range(range).count()
    let mut map = BTreeMap::from(names);
    let names = ["ant", "bee", "cat", "dog"].map(|name| (name.to_string(), name.as_bytes()[0]));
    let numbers = BTreeSet::from([1u8, 4, 9]);
    let shared = BTreeSet::from([1, 4, 9].map(Rc::new));
    map.range_mut::<String, _>(..)
    println!("{:?}", map.range("b".to_string()..).collect::<Vec<_>>());
    println!("{:?}", shared.range::<i32, _>(2..=9).collect::<Vec<_>>());
    println!("{} {:?}", within(&numbers, 2..), counts(&numbers, &1, &9));
    println!("{} {} {}", numbers.range(..).count(), numbers.range(&2..&9).count(), numbers.range(..5).count());
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Ranges whose ends are borrowed.
fn counts<K: Ord>(keys: &BTreeSet<K>, low: &K, high: &K) -> [usize; 3] {
fn main() {
fn within<K: Ord, R: RangeBounds<K>>(keys: &BTreeSet<K>, range: R) -> usize {
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound::{Excluded, Unbounded};
use std::ops::RangeBounds;
use std::rc::Rc;
}
}
}
