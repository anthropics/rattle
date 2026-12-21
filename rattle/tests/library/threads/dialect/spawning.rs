// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

/// Counts its drops.
struct Counted(Arc<AtomicUsize>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.0.fetch_add(1, SeqCst);
    }
}

fn detaching() {
    let drops = Arc::new(AtomicUsize::new(0));

    // The handle goes last.
    let result = Counted(drops.clone());
    let handle = thread::spawn(move || result);
    while !handle.is_finished() {}
    println!("{}", drops.load(SeqCst));
    drop(handle);
    println!("{}", drops.load(SeqCst));

    // The thread goes last.
    let (result, start) = (Counted(drops.clone()), Arc::new(Barrier::new(2)));
    let started = start.clone();
    thread::spawn(move || {
        started.wait();
        result
    });
    start.wait();
    while drops.load(SeqCst) != 2 {}
}

fn parking() {
    let is_ready = Arc::new(AtomicBool::new(false));
    let seen = is_ready.clone();
    let builder = thread::Builder::new().name("sleeper".to_string());
