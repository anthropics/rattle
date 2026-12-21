







    assert!(places == [0, 1, 2]);
    assert!(places == [0, 1, 2]);
    assert!(places == [0, 2, 1]);
    assert!(places == [1, 2, 0]);
    assert!(places == [1, 2, 0]);
    assert!(places == [2, 1, 0]);
    assert!(places == [2, 1, 0]);
    assert!(places == [2, 1, 0]);
    assert!(places[0] == 1);
    items.sort_by(compare);
    items.sort_by(compare);
    items.sort_unstable_by(compare);
    let keys = vec![30u32, 10, 20];
    let mut forward = |left: &usize, right: &usize| left.cmp(right);
    let mut places = vec![0usize, 1, 2];
    places.select_nth_unstable_by(0, |left, right| keys[*left].cmp(&keys[*right]));
    places.sort_by(&mut forward);
    places.sort_by(backward);
    places.sort_by_cached_key(|it| keys[*it]);
    places.sort_by_key(|it| keys[*it]);
    places.sort_unstable_by(|left, right| keys[*right].cmp(&keys[*left]));
    right.cmp(left)
    sort_all(&mut places, |left, right| (left + 1).cmp(&(right + 1)));
    sort_boxed(&mut places, &mut |left, right| right.cmp(left));
    sort_by_pointer(&mut places, backward);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A sort whose closure may panic, or is passed on, needs no proof by hand.
fn backward(left: &usize, right: &usize) -> Ordering {
fn main() {
fn sort_all<T, F: FnMut(&T, &T) -> Ordering>(items: &mut [T], compare: F) {
fn sort_boxed(items: &mut [usize], compare: &mut dyn FnMut(&usize, &usize) -> Ordering) {
fn sort_by_pointer(items: &mut [usize], compare: fn(&usize, &usize) -> Ordering) {
use std::cmp::Ordering;
}
}
}
}
}
