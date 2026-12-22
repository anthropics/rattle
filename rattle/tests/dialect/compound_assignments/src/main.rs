









            is_dropped,
            value: 1,
        &10
        &5
        .value,
        chosen = &mut second;
        index = 1;
        is_dropped.get(),
        self.is_dropped.set(true)
        sums[0] += &Noted {
        }
    );
    *chosen += {
    *position += jumps.get(*position).unwrap_or(&1);
    assert!(!was_early && is_dropped.get());
    assert!(*chosen == 2 && first == 11);
    assert!(counts[0] == 5 && counts[index] == 0);
    assert!(sums[1] == 9);
    counts[index] += {
    fn drop(&mut self) {
    is_dropped: &'a Cell<bool>,
    jump(&mut sums[1], &jumps);
    let ((), was_early) = (
    let (mut counts, mut index) = ([0, 0], 0);
    let (mut first, mut second) = (1, 2);
    let (mut sums, is_dropped) = ([0], &Cell::new(false));
    let (mut sums, jumps) = ([1, 0], [5, 2, 7]);
    let mut chosen = &mut first;
    place_comes_first();
    sums[1] += jumps.get(sums[0]).unwrap();
    temporary_lasts_for_statement();
    value: u8,
    value_changes_pointer();
    value_reads_place();
    }
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `place += reference` runs in the order of a method call.
fn jump(position: &mut usize, jumps: &[usize]) {
fn main() {
fn place_comes_first() {
fn temporary_lasts_for_statement() {
fn value_changes_pointer() {
fn value_reads_place() {
impl Drop for Noted<'_> {
struct Noted<'a> {
use std::cell::Cell;
}
}
}
}
}
}
}
}
