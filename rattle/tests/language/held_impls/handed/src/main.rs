









        if depth == 0 { *self } else { N::next(depth) + *self }
        return bulky(depth);
        step(depth - 1)
    #[inline(never)]
    assert_eq!(step(black_box(10_000)), 10_001);
    black_box(&mut buffer)[7] as u64
    black_box(job.run::<Down>(depth))
    buffer[at as usize % 2000] = 1;
    fn next(depth: u64) -> u64 {
    fn next(depth: u64) -> u64;
    fn run<N: Next>(&self, depth: u64) -> u64 {
    fn run<N: Next>(&self, depth: u64) -> u64;
    if depth == u64::MAX {
    let job: &dyn Job = black_box(&1u64);
    let mut buffer = [0u8; 2000];
    }
    }
    }
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A recursion through an impl that a `dyn`'s generic method is handed keeps its frames small.
fn bulky(at: u64) -> u64 {
fn main() {
fn step(depth: u64) -> u64 {
impl Job for u64 {
impl Next for Down {
struct Down;
trait Job {
trait Next {
use std::hint::black_box;
}
}
}
}
}
}
}
