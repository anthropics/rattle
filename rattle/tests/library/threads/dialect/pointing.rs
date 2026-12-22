



    println!("{}", on_a_thread(&String::from("four"), String::len));
    thread::scope(|scope| scope.spawn(move || read(item)).join().unwrap())
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A scoped thread calls a function pointer on what it borrows.
fn main() {
fn on_a_thread<T: Sync, R: Send>(item: &T, read: fn(&T) -> R) -> R {
use std::thread;
}
}
