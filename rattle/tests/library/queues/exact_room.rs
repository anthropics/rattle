


    heap.reserve_exact(1);
    let mut heap = BinaryHeap::from(vec![1u32; 100]);
    println!("{}", heap.capacity());
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `reserve_exact` doesn't double a heap.
fn main() {
use std::collections::BinaryHeap;
}
