










                thread::park();
            thread::current()
            while !seen.load(SeqCst) {
            }
        .spawn(move || {
        .unwrap();
        result
        scope.spawn(|| high[0] + high[1]).join().unwrap()
        scope.spawn(|| low.reverse());
        self.0.fetch_add(1, SeqCst);
        started.wait();
        thread::park_timeout(Duration::from_millis(5));
        })
    // The handle goes last.
    // The thread goes last.
    detaching();
    drop(handle);
    fn drop(&mut self) {
    handle.thread().unpark();
    is_ready.store(true, SeqCst);
    let (result, start) = (Counted(drops.clone()), Arc::new(Barrier::new(2)));
    let [low, high] = &mut halves;
    let builder = thread::Builder::new().name("sleeper".to_string());
    let drops = Arc::new(AtomicUsize::new(0));
    let handle = builder
    let handle = thread::spawn(move || result);
    let id = handle.thread().id();
    let is_ready = Arc::new(AtomicBool::new(false));
    let mut halves = [[1, 2], [3, 4]];
    let result = Counted(drops.clone());
    let seen = is_ready.clone();
    let sleeper = handle.join().unwrap();
    let small = thread::Builder::new().stack_size(1);
    let start = Instant::now();
    let started = start.clone();
    let total = thread::scope(|scope| {
    let work = || println!("{}", std::hint::black_box(&mut [0u8; 8000]).len());
    parking();
    println!("{:?} {} {}", sleeper.name(), sleeper.id() == id, thread::current().id() == id);
    println!("{halves:?} {total}");
    println!("{}", drops.load(SeqCst));
    println!("{}", drops.load(SeqCst));
    println!("{}", thread::spawn(|| Err::<u8, u8>(1)).join().is_ok());
    scoping();
    small.spawn(work).unwrap().join().unwrap();
    start.wait();
    thread::current().unpark();
    thread::park_timeout(Duration::MAX);
    thread::spawn(move || {
    while !handle.is_finished() {}
    while drops.load(SeqCst) != 2 {}
    while start.elapsed() < Duration::from_millis(5) {
    }
    }
    });
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// Counts its drops.
fn detaching() {
fn main() {
fn parking() {
fn scoping() {
impl Drop for Counted {
struct Counted(Arc<AtomicUsize>);
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};
}
}
}
}
}
