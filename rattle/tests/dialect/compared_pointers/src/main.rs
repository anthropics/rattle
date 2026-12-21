// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A comparison reads its left pointer before its right operand runs.

struct Link {
    next: *mut Link,
}

impl Link {
    fn take_next(&mut self) -> *mut Link {
        std::mem::replace(&mut self.next, std::ptr::null_mut())
    }
}

fn main() {
    let mut last = Link {
        next: std::ptr::null_mut(),
    };
    let mut first = Link {
