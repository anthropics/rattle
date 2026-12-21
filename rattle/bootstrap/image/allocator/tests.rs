













                let layout = Layout::from_size_align(size, if random(20) == 0 { 1 << random(14) } else { 8 }).unwrap();
                let slots = &slots;
                Marked { start: unsafe { Allocator.alloc_zeroed(layout) }, layout, mark: 0 }
                scope.spawn(move || churn(slots, 8 * round + thread));
            continue;
            for thread in 0..8 {
            None => {
            Some(block) => block,
            unsafe { Allocator.dealloc(block.start, block.layout) };
            }
            }
        (state >> 33) as usize % below
        *slot = Some(block);
        assert!(!size.is_power_of_two() || size_of_class(class) == size.max(16));
        assert!(blocks.iter().enumerate().all(|(at, block)| block[0] == at as u8 && block[size - 1] == at as u8));
        assert!(class == 0 || size_of_class(class - 1) < size);
        assert!(size <= size_of_class(class) && size_of_class(class) % 16 == 0);
        assert!(unsafe { slice::from_raw_parts(self.start, length) }.iter().all(|&byte| byte == self.mark));
        assert_eq!(self.start.addr() % self.layout.align(), 0);
        block.check(block.layout.size());
        block.check(kept);
        block.fill(random(256) as u8);
        block.layout = Layout::from_size_align(size, block.layout.align()).unwrap();
        block.start = unsafe { Allocator.realloc(block.start, block.layout, size) };
        if random(3) == 0 {
        let blocks: Vec<_> = (0..2 * CHUNK / size).map(|at| vec![at as u8; size]).collect();
        let class = class_of_size(size);
        let kept = size.min(block.layout.size());
        let limit = if random(500) == 0 { 2 * LARGEST } else { 1 << random(12) };
        let mut block = match slot.take() {
        let mut slot = lock(&slots[random(slots.len())]);
        let size = 1 + random(limit);
        self.mark = mark;
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        thread::scope(|scope| {
        unsafe { self.start.write_bytes(mark, self.layout.size()) };
        }
        });
        };
    fn check(&self, length: usize) {
    fn fill(&mut self, mark: u8) {
    for _ in 0..20_000 {
    for round in 0..4 {
    for size in 1..=LARGEST {
    for size in [1000, 3000] {
    layout: Layout,
    let mut random = |below: usize| {
    let slots: Vec<_> = (0..20_000).map(|_| Mutex::new(None)).collect();
    mark: u8,
    start: *mut u8,
    }
    }
    }
    }
    }
    }
    };
#[global_allocator]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// A block whose bytes are all `mark`.
/// Makes, resizes and frees random blocks in slots that other threads use too.
fn a_span_is_whole_after_its_pages_went_back() {
fn blocks_keep_their_bytes_as_threads_come_and_go() {
fn churn(slots: &[Mutex<Option<Marked>>], mut state: u64) {
fn each_size_gets_the_smallest_class_that_fits() {
impl Marked {
static ALLOCATOR: Allocator = Allocator;
struct Marked {
unsafe impl Send for Marked {}
use std::{slice, thread};
use super::*;
}
}
}
}
}
}
