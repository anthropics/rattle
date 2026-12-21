// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `place += reference` runs in the order of a method call.

use std::cell::Cell;

struct Noted<'a> {
    value: u8,
    is_dropped: &'a Cell<bool>,
}

impl Drop for Noted<'_> {
    fn drop(&mut self) {
        self.is_dropped.set(true)
    }
}

fn jump(position: &mut usize, jumps: &[usize]) {
    *position += jumps.get(*position).unwrap_or(&1);
}

fn value_reads_place() {
    let (mut sums, jumps) = ([1, 0], [5, 2, 7]);
    sums[1] += jumps.get(sums[0]).unwrap();
    jump(&mut sums[1], &jumps);
    assert!(sums[1] == 9);
}

fn place_comes_first() {
    let (mut counts, mut index) = ([0, 0], 0);
    counts[index] += {
        index = 1;
        &5
