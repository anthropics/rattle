










        *self
        return bulky(depth);
        step(depth - 1)
    #[inline(never)]
    assert_eq!(step(black_box(12_000)), 12_001);
    black_box(&mut buffer)[7] as u64
    buffer[at as usize % 2000] = 1;
    fn next(depth: u64) -> u64 {
    fn next(depth: u64) -> u64;
    fn run(self: Box<Self>) -> u64 {
    fn run(self: Box<Self>) -> u64;
    if depth == 0 { own } else { N::next(depth) + own }
    if depth == u64::MAX {
    let mut buffer = [0u8; 2000];
    let own = job.run();
    start::<Down>(black_box(Box::new(1u64)), depth)
    }
    }
    }
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A recursion through a bound's method, in code that stays shared, keeps its frames small.
/// It opens a `dyn`, so the optimizer leaves it alone.
fn bulky(at: u64) -> u64 {
fn main() {
fn start<N: Next>(job: Box<dyn Job>, depth: u64) -> u64 {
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
}
