// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! When a constant first needs an item, and whether it needs it at all, doesn't change its value.

/// The sum of the first odd numbers, which is a square, goes to a function that only this constant has.
macro_rules! squares {
    ($($name:ident: $count:literal,)*) => {$(
        const $name: u64 = {
            const fn less_one(it: u64) -> u64 {
                it - 1
            }
            let (mut sum, mut turn) = (0, 0);
            while turn < $count {
                sum += 2 * turn + 1;
                turn += 1;
            }
            less_one(sum)
        };
    )*};
}

squares! { BRIEF: 9, SHORT: 150, MIDDLE: 400, LONG: 1100, LONGEST: 30000, }

const fn doublings(mut left: u32) -> u32 {
    let mut count = 0;
    while left > 0 {
        (left, count) = (left - 1, count + 2);
    }
    count
}

const fn refuses() -> u32 {
    panic!("never called")
}

const fn spins() -> u32 {
