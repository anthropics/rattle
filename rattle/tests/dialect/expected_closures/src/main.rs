// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures that get their signatures and their kinds from what is around them.

fn build<T>(start: impl FnOnce() -> T, item: u8, add: impl FnOnce(&mut T, u8)) -> T {
    let mut built = start();
    add(&mut built, item);
    built
}

trait Measure: Fn(&str) -> usize {}

impl<F: Fn(&str) -> usize> Measure for F {}

fn measured(measure: impl Measure) -> usize {
    measure("ab")
}

fn twice<F: FnOnce() -> u8 + Fn() -> u8>(function: F) -> u8 {
    function() + function()
}
