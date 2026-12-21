// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursion through a bound's method, in code that stays shared, keeps its frames small.

use std::hint::black_box;

trait Job {
    fn run(self: Box<Self>) -> u64;
}

impl Job for u64 {
    fn run(self: Box<Self>) -> u64 {
        *self
    }
}

trait Next {
    fn next(depth: u64) -> u64;
}

struct Down;

impl Next for Down {
    #[inline(never)]
    fn next(depth: u64) -> u64 {
        step(depth - 1)
