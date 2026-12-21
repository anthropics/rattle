








            *changed.wait_while(turn.lock().unwrap(), |turn| *turn % 2 == 0).unwrap() += 1;
            *is_ready.lock().unwrap() = true;
            changed.notify_one();
            changed.notify_one();
            thread::sleep(pause);
        *waited.unwrap().0 += 1;
        changed.notify_all();
        changed.notify_one();
        for _ in 0..100 {
        let (turn, changed) = &*copy;
        let start = Instant::now();
        let waited = changed.wait_timeout(is_ready.lock().unwrap(), timeout).unwrap().1;
        let waited = changed.wait_timeout_while(turn.lock().unwrap(), Duration::MAX, |turn| *turn % 2 == 1);
        println!("the door");
        println!("{}", waited.timed_out() == (start.elapsed() >= timeout));
        scope.spawn(|| drop(changed.wait_while(is_ready.lock().unwrap(), |is_ready| !*is_ready)));
        scope.spawn(|| {
        thread::sleep(pause);
        }
        });
    *lock.get_mut().unwrap() += 1;
    *mutex.get_mut().unwrap() = Some(3);
    *mutex.try_lock().unwrap() = Some(2);
    alone();
    drop(guard);
    drop(guard);
    drop(reader);
    fn unlock(&self) {
    for _ in 0..100 {
    let (guard, waited) = changed.wait_timeout_while(turn.lock().unwrap(), short, |turn| *turn == 0).unwrap();
    let (is_ready, changed) = (Mutex::new(false), Condvar::new());
    let (pause, timeout) = (Duration::from_millis(10), Duration::from_millis(200));
    let (turn, changed) = &*shared;
    let copy = shared.clone();
    let guard = mutex.lock().unwrap();
    let mut lock = RwLock::new(1);
    let mut mutex = Mutex::new(Some(1));
    let other = thread::spawn(move || {
    let reader = lock.read().unwrap();
    let shared = Arc::new((Mutex::new(0), Condvar::new()));
    let short = Duration::from_millis(2);
    let writer = lock.write().unwrap();
    Mutex::new(Door).lock().unwrap().unlock();
    other.join().unwrap();
    passed_over();
    println!("{:?}", mutex.into_inner().unwrap());
    println!("{:?}", mutex.try_lock());
    println!("{guard:?} {mutex:?} {}", matches!(mutex.try_lock(), Err(TryLockError::WouldBlock)));
    println!("{guard} {waited:?}");
    println!("{mutex:?} {:?}", mutex.lock().unwrap_or_else(|error| error.into_inner()).is_some());
    println!("{reader} {lock:?} {}", lock.try_write().is_err());
    println!("{writer} {lock:?}");
    println!("{}", turn.lock().unwrap());
    thread::scope(|scope| {
    waiting();
    }
    }
    });
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// The one notice wakes the thread that slept first, so the other times out.
fn alone() {
fn main() {
fn passed_over() {
fn waiting() {
impl Door {
struct Door;
use std::sync::{Arc, Condvar, Mutex, RwLock, TryLockError};
use std::thread;
use std::time::{Duration, Instant};
}
}
}
}
}
