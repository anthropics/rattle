// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A cast takes either of its types from a later use.

trait Gauge {
    fn read(&self) -> u8;
}

impl Gauge for u8 {
    fn read(&self) -> u8 {
        *self
    }
}

#[derive(Clone, Copy)]
enum Level {
    Low = 3,
    High = 9,
}

fn double(number: u64) -> u64 {
    number * 2
}

fn numbers() {
    assert!(double(Level::High as _) == 18);

    let (flag, bit, address) = (true as _, true as _, &7u8 as *const u8 as _);
    let (flag, bit, address): (bool, u8, u64) = (flag, bit, address);
    assert!(flag && bit == 1 && address != 0);

    // A literal keeps its default type.
    let ones: u64 = -1 as _;
    assert!(ones == u64::MAX);

