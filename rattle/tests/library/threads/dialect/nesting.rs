






            Builder::new().spawn_scoped(scope, || late = 1).unwrap();
            thread::sleep(Duration::from_millis(20));
        return;
        scope.spawn(|| {
        total.fetch_add(first, Relaxed);
        });
    // The scope's own closure has returned by the time that the second thread starts.
    if first == last {
    let inner = thread::scope(|scope| scope.spawn(|| scope.spawn(|| &numbers[1])).join().unwrap().join().unwrap());
    let middle = (first + last) / 2;
    let mut late = 0;
    let numbers = [1, 2];
    let total = AtomicU32::new(0);
    println!("{inner} {}", hand_down("three"));
    println!("{late}");
    println!("{}", total.load(Relaxed));
    scope.spawn(move || add_up(scope, first, middle, total));
    scope.spawn(move || add_up(scope, middle + 1, last, total));
    thread::scope(|scope| add_up(scope, 1, 7, &total));
    thread::scope(|scope| scope.spawn(move || scope.spawn(move || value).join().unwrap()).join().unwrap())
    thread::scope(|scope| {
    }
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A scoped thread starts others in its scope, which waits for them all.
fn add_up<'scope>(scope: &'scope Scope<'scope, '_>, first: u32, last: u32, total: &'scope AtomicU32) {
fn hand_down<T: Send>(value: T) -> T {
fn main() {
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::thread::{self, Builder, Scope};
use std::time::Duration;
}
}
}
