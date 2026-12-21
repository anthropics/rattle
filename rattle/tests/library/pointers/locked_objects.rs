




















                    tally.lock().unwrap().add(amount);
                copy.write().unwrap().add(1);
                for tally in &tallies {
                }
            for _ in 0..1000 {
            for _ in 0..1000 {
            }
            }
        calls
        calls += step;
        DROPS.fetch_add(1, SeqCst);
        let (first, second) = (tally.read().unwrap(), tally.try_read().unwrap());
        let copy = Arc::clone(&tally);
        let tallies = tallies.clone();
        let writer = thread::spawn(move || {
        println!("{} {} {}", first.total(), second.total(), tally.try_write().is_err());
        self.0
        self.0 += amount;
        self.0.push(amount);
        self.1 += 1;
        self.1 as u64
        sum.lock().unwrap().0 += 1;
        thread.join().unwrap();
        threads.push(thread::spawn(move || {
        while tally.read().unwrap().total() < 1000 {}
        writer.join().unwrap();
        }));
        });
    (count.lock().unwrap())(2);
    drop(guard);
    drop(sum);
    drop(tallies);
    fn add(&mut self, amount: u64) {
    fn add(&mut self, amount: u64) {
    fn add(&mut self, amount: u64);
    fn drop(&mut self) {
    fn total(&self) -> u64 {
    fn total(&self) -> u64 {
    fn total(&self) -> u64;
    for _ in 0..1000 {
    for amount in 1..=4 {
    for tally in tallies {
    for thread in threads {
    let count: Arc<Mutex<dyn FnMut(u32) -> u32 + Send>> = Arc::new(Mutex::new(move |step| {
    let guard = locked(&tallies[0]);
    let log = Arc::new(RwLock::new(Log(Vec::new(), 0)));
    let mut calls = 0;
    let mut threads = Vec::new();
    let shown: Arc<Mutex<dyn Debug>> = text;
    let sink = text.clone() as Arc<Mutex<dyn Write + Send>>;
    let sum = Arc::new(Mutex::new(Sum(0)));
    let tallies: [Arc<RwLock<dyn Tally + Send + Sync>>; 2] = [log.clone(), Arc::new(RwLock::new(Sum(0)))];
    let tallies: Vec<Shared> = vec![sum.clone(), Arc::new(Mutex::new(Log(Vec::new(), 0)))];
    let text = Arc::new(Mutex::new(String::new()));
    let weak: Weak<Mutex<dyn Tally + Send>> = Arc::downgrade(&tallies[0]);
    library_traits();
    mutexes();
    println!("{shown:?}");
    println!("{} {} {}", guard.total(), sum.try_lock().is_err(), tallies[0].try_lock().is_err());
    println!("{} {}", log.read().unwrap().0.len(), DROPS.load(SeqCst));
    println!("{} {}", size_of::<Shared>() / size_of::<usize>(), Arc::strong_count(&tallies[0]));
    println!("{} {}", weak.upgrade().is_none(), DROPS.load(SeqCst));
    println!("{} {}", weak.upgrade().unwrap().lock().unwrap().total(), DROPS.load(SeqCst));
    println!("{}", tallies[1].try_lock().unwrap().total());
    readers_and_writers();
    tally.lock().unwrap()
    write!(sink.lock().unwrap(), "{} calls", (*count.lock().unwrap())(3)).unwrap();
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }));
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// It needs more alignment than a lock does.
fn library_traits() {
fn locked(tally: &Mutex<dyn Tally + Send>) -> MutexGuard<'_, dyn Tally + Send + 'static> {
fn main() {
fn mutexes() {
fn readers_and_writers() {
impl Drop for Sum {
impl Tally for Log {
impl Tally for Sum {
static DROPS: AtomicUsize = AtomicUsize::new(0);
struct Log(Vec<u64>, u128);
struct Sum(u64);
trait Tally {
type Shared = Arc<Mutex<dyn Tally + Send>>;
use std::fmt::{Debug, Write};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex, MutexGuard, RwLock, Weak};
use std::thread;
}
}
}
}
}
}
}
}
}
