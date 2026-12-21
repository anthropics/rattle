// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursion through an impl that a `dyn`'s generic method is handed keeps its frames small.

use std::hint::black_box;

trait Next {
    fn next(depth: u64) -> u64;
}

struct Down;

impl Next for Down {
    #[inline(never)]
    fn next(depth: u64) -> u64 {
        step(depth - 1)
    }
}

trait Job {
    fn run<N: Next>(&self, depth: u64) -> u64;
}

