







        other.0.cmp(&self.0)
    assert!(*odds.select_nth_unstable(0).1 == Odd(1));
    assert!(has(Odd(1)..Odd(3), Odd(2)));
    assert!(max_by_key(1, 2, |it| Odd(*it)) == 2);
    assert!(min_by_key(1, 2, |it| Odd(*it)) == 1);
    assert!(numbers == [1, 2, 3]);
    fn cmp(&self, other: &Odd) -> Ordering {
    let mut numbers = vec![2u8, 1, 3];
    let mut odds = [Odd(2), Odd(1), Odd(3)];
    numbers.sort_by_cached_key(|it| Odd(*it));
    range.contains(&key)
    }
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! These go by `<`, even where `cmp` disagrees.
fn has<K: PartialOrd>(range: impl RangeBounds<K>, key: K) -> bool {
fn main() {
impl Ord for Odd {
struct Odd(u8);
use std::cmp::{Ordering, max_by_key, min_by_key};
use std::ops::RangeBounds;
}
}
}
