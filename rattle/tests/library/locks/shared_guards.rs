// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{LazyLock, RwLock};
use std::thread;

static MADE: AtomicUsize = AtomicUsize::new(0);
static TABLE: LazyLock<Vec<usize>> = LazyLock::new(|| vec![MADE.fetch_add(1, Relaxed) + 7; 3]);

fn main() {
    let lock = RwLock::new(vec![1, 2, 3]);
    let reader = lock.read().unwrap();
    let sum = thread::scope(|scope| scope.spawn(|| reader.iter().sum::<u32>()).join().unwrap());
    drop(reader);
