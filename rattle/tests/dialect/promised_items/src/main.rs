




        last = kept(&all).next_back();
        let all = [&value];
    all.iter()
    all.iter().copied()
    assert!(both_ways(&[1, 2]).next_back() == Some(&2));
    assert!(last == Some(&3));
    let (value, last);
    value = 3;
    {
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A returned type with a lifetime bound fixes its supertrait's associated type to a borrow.
fn both_ways<T>(all: &[T]) -> impl DoubleEndedIterator<Item = &T> + '_ {
fn kept<'a, 'b, T>(all: &'a [&'b T]) -> impl DoubleEndedIterator<Item = &'b T> + 'a {
fn main() {
}
}
}
