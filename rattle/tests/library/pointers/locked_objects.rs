// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::fmt::{Debug, Write};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex, MutexGuard, RwLock, Weak};
use std::thread;

static DROPS: AtomicUsize = AtomicUsize::new(0);

trait Tally {
    fn add(&mut self, amount: u64);
    fn total(&self) -> u64;
}

struct Sum(u64);

impl Tally for Sum {
    fn add(&mut self, amount: u64) {
        self.0 += amount;
    }

    fn total(&self) -> u64 {
        self.0
    }
}

impl Drop for Sum {
    fn drop(&mut self) {
        DROPS.fetch_add(1, SeqCst);
    }
}

/// It needs more alignment than a lock does.
struct Log(Vec<u64>, u128);

impl Tally for Log {
    fn add(&mut self, amount: u64) {
        self.0.push(amount);
        self.1 += 1;
    }

    fn total(&self) -> u64 {
        self.1 as u64
    }
}

type Shared = Arc<Mutex<dyn Tally + Send>>;

fn locked(tally: &Mutex<dyn Tally + Send>) -> MutexGuard<'_, dyn Tally + Send + 'static> {
    tally.lock().unwrap()
}

fn mutexes() {
    let sum = Arc::new(Mutex::new(Sum(0)));
    let tallies: Vec<Shared> = vec![sum.clone(), Arc::new(Mutex::new(Log(Vec::new(), 0)))];
    println!("{} {}", size_of::<Shared>() / size_of::<usize>(), Arc::strong_count(&tallies[0]));

    let mut threads = Vec::new();
    for amount in 1..=4 {
        let tallies = tallies.clone();
        threads.push(thread::spawn(move || {
            for _ in 0..1000 {
                for tally in &tallies {
