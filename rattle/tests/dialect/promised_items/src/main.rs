// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned type with a lifetime bound fixes its supertrait's associated type to a borrow.

fn both_ways<T>(all: &[T]) -> impl DoubleEndedIterator<Item = &T> + '_ {
    all.iter()
}

fn kept<'a, 'b, T>(all: &'a [&'b T]) -> impl DoubleEndedIterator<Item = &'b T> + 'a {
    all.iter().copied()
}
