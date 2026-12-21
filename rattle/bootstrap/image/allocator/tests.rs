// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;
use std::{slice, thread};

#[global_allocator]
static ALLOCATOR: Allocator = Allocator;

#[test]
fn each_size_gets_the_smallest_class_that_fits() {
    for size in 1..=LARGEST {
        let class = class_of_size(size);
        assert!(size <= size_of_class(class) && size_of_class(class) % 16 == 0);
        assert!(class == 0 || size_of_class(class - 1) < size);
        assert!(!size.is_power_of_two() || size_of_class(class) == size.max(16));
    }
}

/// A block whose bytes are all `mark`.
struct Marked {
    start: *mut u8,
    layout: Layout,
    mark: u8,
}

unsafe impl Send for Marked {}

impl Marked {
    fn check(&self, length: usize) {
        assert_eq!(self.start.addr() % self.layout.align(), 0);
        assert!(unsafe { slice::from_raw_parts(self.start, length) }.iter().all(|&byte| byte == self.mark));
    }

    fn fill(&mut self, mark: u8) {
        unsafe { self.start.write_bytes(mark, self.layout.size()) };
        self.mark = mark;
    }
}

/// Makes, resizes and frees random blocks in slots that other threads use too.
fn churn(slots: &[Mutex<Option<Marked>>], mut state: u64) {
    let mut random = |below: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (state >> 33) as usize % below
    };

    for _ in 0..20_000 {
