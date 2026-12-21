









        add(count);
    *count.lock()
    *guard += 1;
    count.lock()
    drop(guard);
    for _ in 0..100 {
    inner.push(2);
    let count = Arc::new(Mutex::new(0));
    let mut guard = count.lock();
    let mut inner = outer.lock();
    let nested = Mutex::new(Mutex::new(vec![1]));
    let other = count.clone();
    let outer = nested.lock();
    println!("{:?}", *inner);
    println!("{}", *count.lock());
    println!("{}", *guard);
    show(take(&count));
    thread::join(move || add_often(&other), || add_often(&count));
    under(&count, |it| *it += 1);
    work(&mut *mutex.lock());
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A mutex with no level needs no clause and no proof, whatever its holder does.
fn add(count: &Mutex<u32>) -> u32 {
fn add_often(count: &Mutex<u32>) {
fn main() {
fn show(guard: MutexGuard<'_, u32>) {
fn take(count: &Mutex<u32>) -> MutexGuard<'_, u32> {
fn under<T, F: FnOnce(&mut T)>(mutex: &Mutex<T>, work: F) {
use std::lang::rust::native::sync::{Arc, Mutex, MutexGuard};
use std::lang::rust::native::thread;
}
}
}
}
}
}
