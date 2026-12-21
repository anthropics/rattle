






    let (mutex, rw_lock) = (Mutex::new(vec![10u8]), RwLock::new(255u8));
    let _guards = (mutex.lock().unwrap(), rw_lock.write().unwrap());
    let mutex: Arc<Mutex<dyn Debug>> = Arc::new(Mutex::new(11));
    let rw_lock: Arc<RwLock<dyn Debug>> = Arc::new(RwLock::new(12));
    println!("{lock:?} {lock:02x?} {lock:#?}");
    show(&LazyLock::new(|| 13));
    show(&mutex);
    show(&mutex);
    show(&mutex);
    show(&OnceLock::<u8>::new());
    show(&rw_lock);
    show(&rw_lock);
    show(&rw_lock);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A lock passes a hole's options on to its value.
fn main() {
fn show(lock: &impl Debug) {
use std::fmt::Debug;
use std::sync::{Arc, LazyLock, Mutex, OnceLock, RwLock};
}
}
