// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What collections grow to at first.

use std::collections::{HashMap, VecDeque};

fn queue_of<T>(item: T) -> usize {
    let mut queue = VecDeque::new();
    queue.push_back(item);
    queue.capacity()
}

fn vector_of<T>(item: T) -> usize {
    let mut vector = Vec::new();
    vector.push(item);
    vector.capacity()
}

fn main() {
