// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::cmp::Ordering;

trait Picker {
    fn least<T: Ord + Copy>(&self, a: T, b: T) -> T;

    fn same<T: PartialEq>(&self, a: &[T], b: &[T]) -> bool {
        a == b
    }
}

struct First;

impl Picker for First {
    fn least<T: Ord + Copy>(&self, a: T, b: T) -> T {
        if a < b { a } else { b }
    }
}

trait Named: PartialEq<u8> {}

struct Number(u8);

impl PartialEq<u8> for Number {
    fn eq(&self, other: &u8) -> bool {
        self.0 == *other
    }
}

impl Named for Number {}

#[derive(PartialEq, Eq)]
struct Backward(u8);

impl PartialOrd for Backward {
    fn partial_cmp(&self, other: &Backward) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Backward {
    fn cmp(&self, other: &Backward) -> Ordering {
        other.0.cmp(&self.0)
    }
}

fn pair(number: u8) -> impl Ord {
