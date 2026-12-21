// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::sync::{Arc, Condvar, Mutex, RwLock, TryLockError};
use std::thread;
use std::time::{Duration, Instant};

struct Door;

impl Door {
    fn unlock(&self) {
        println!("the door");
    }
}

fn alone() {
    let mut mutex = Mutex::new(Some(1));
    let guard = mutex.lock().unwrap();
    println!("{guard:?} {mutex:?} {}", matches!(mutex.try_lock(), Err(TryLockError::WouldBlock)));
    println!("{:?}", mutex.try_lock());
    drop(guard);
    *mutex.try_lock().unwrap() = Some(2);
    println!("{mutex:?} {:?}", mutex.lock().unwrap_or_else(|error| error.into_inner()).is_some());
    *mutex.get_mut().unwrap() = Some(3);
    println!("{:?}", mutex.into_inner().unwrap());
    Mutex::new(Door).lock().unwrap().unlock();

    let mut lock = RwLock::new(1);
    let reader = lock.read().unwrap();
    println!("{reader} {lock:?} {}", lock.try_write().is_err());
    drop(reader);
    *lock.get_mut().unwrap() += 1;
    let writer = lock.write().unwrap();
    println!("{writer} {lock:?}");
}

fn waiting() {
    let shared = Arc::new((Mutex::new(0), Condvar::new()));
    let (turn, changed) = &*shared;
    let short = Duration::from_millis(2);
    let (guard, waited) = changed.wait_timeout_while(turn.lock().unwrap(), short, |turn| *turn == 0).unwrap();
    println!("{guard} {waited:?}");
    drop(guard);
