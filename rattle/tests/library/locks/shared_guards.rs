




            scope.spawn(|| assert_eq!(TABLE[2], 7));
        for _ in 0..8 {
        }
    drop(LazyLock::new(move || unused.len()));
    drop(reader);
    let len = thread::scope(|scope| scope.spawn(|| writer.len()).join().unwrap());
    let lock = RwLock::new(vec![1, 2, 3]);
    let mut writer = lock.write().unwrap();
    let reader = lock.read().unwrap();
    let sum = thread::scope(|scope| scope.spawn(|| reader.iter().sum::<u32>()).join().unwrap());
    let unused = String::from("dropped with its closure");
    println!("{sum} {len}");
    println!("{} {:?}", MADE.load(Relaxed), *TABLE);
    thread::scope(|scope| {
    writer.push(sum);
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
static MADE: AtomicUsize = AtomicUsize::new(0);
static TABLE: LazyLock<Vec<usize>> = LazyLock::new(|| vec![MADE.fetch_add(1, Relaxed) + 7; 3]);
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{LazyLock, RwLock};
use std::thread;
}
