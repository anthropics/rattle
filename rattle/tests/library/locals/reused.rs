// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::cell::Cell;
use std::thread::{self, Builder};

thread_local! {
    static COUNT: Cell<u64> = const { Cell::new(0) };
    static WORDS: Cell<[u64; 700]> = const { Cell::new([0; 700]) };
    static START: Cell<u64> = const { Cell::new(7) };
}

// A thread may run where another has ended, and still has to find its own thread locals new.
fn finds_and_spoils() -> u64 {
    let found = COUNT.get() + WORDS.get().iter().sum::<u64>() + START.get();
    COUNT.set(u64::MAX);
    WORDS.set([3; 700]);
    START.set(0);
    found
