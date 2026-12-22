



        last = kept(&[&value]).next_back();
        let value = 3;
    all.iter().copied()
    let last;
    println!("{last:?}");
    std::iter::empty()
    {
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A lifetime bound on a returned type doesn't excuse what its items borrow.
fn kept<'a, 'b, T>(all: &'a [&'b T]) -> impl DoubleEndedIterator<Item = &'b T> + 'a {
fn main() {
fn unbounded<'a, T>(_: &'a u8) -> impl DoubleEndedIterator<Item = &'a T> + 'a {
}
}
}
