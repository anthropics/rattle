// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Barrier, RwLock};
use std::thread;

const THREADS: usize = 8;
const ROUNDS: usize = 100_000;

fn main() {
    let lock = RwLock::new(7u32);
    let (barrier, refused) = (Barrier::new(THREADS), AtomicUsize::new(0));
    thread::scope(|scope| {
        for _ in 0..THREADS {
            let (lock, barrier, refused) = (&lock, &barrier, &refused);
            scope.spawn(move || {
                barrier.wait();
                for _ in 0..ROUNDS {
