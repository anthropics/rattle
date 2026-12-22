




                        refused.fetch_add(1, Relaxed);
                    drop(lock.read());
                    if lock.try_read().is_err() {
                    }
                barrier.wait();
                for _ in 0..ROUNDS {
                }
            let (lock, barrier, refused) = (&lock, &barrier, &refused);
            scope.spawn(move || {
            });
        for _ in 0..THREADS {
        }
    drop(reader);
    drop(writer);
    let (barrier, refused) = (Barrier::new(THREADS), AtomicUsize::new(0));
    let lock = RwLock::new(7u32);
    let reader = lock.read().unwrap();
    let writer = lock.write().unwrap();
    println!("refused among readers: {}", refused.load(Relaxed));
    println!("{} {}", lock.try_read().is_ok(), lock.try_write().is_ok());
    println!("{} {}", lock.try_read().is_ok(), lock.try_write().is_ok());
    println!("{}", lock.try_write().is_ok());
    thread::scope(|scope| {
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
const ROUNDS: usize = 100_000;
const THREADS: usize = 8;
fn main() {
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Barrier, RwLock};
use std::thread;
}
