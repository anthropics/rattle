// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::cell::Cell;

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

fn writes_through_two_references() {
    let mut numbers = [1u16, 2, 3];
    let first = Cell::from_mut(&mut numbers[1]);
    let second = first;
    first.set(second.get() * 10);
    second.set(first.get() + 1);
    println!("{numbers:?}");
}
