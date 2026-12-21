// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sort whose closure may panic, or is passed on, needs no proof by hand.

use std::cmp::Ordering;

fn sort_all<T, F: FnMut(&T, &T) -> Ordering>(items: &mut [T], compare: F) {
    items.sort_by(compare);
}

fn sort_boxed(items: &mut [usize], compare: &mut dyn FnMut(&usize, &usize) -> Ordering) {
    items.sort_unstable_by(compare);
}

fn backward(left: &usize, right: &usize) -> Ordering {
    right.cmp(left)
}

fn sort_by_pointer(items: &mut [usize], compare: fn(&usize, &usize) -> Ordering) {
    items.sort_by(compare);
}

fn main() {
