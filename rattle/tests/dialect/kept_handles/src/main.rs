





    // This thread ends with a handle that it didn't join.
    assert_eq!(handle.join().unwrap(), 4);
    let handle = PENDING.with_borrow_mut(|pending| pending.pop()).unwrap();
    PENDING.with_borrow_mut(|pending| pending.push(thread::spawn(move || result)));
    start(4);
    static PENDING: RefCell<Vec<JoinHandle<u8>>> = RefCell::new(Vec::new());
    thread::spawn(|| start(1)).join().unwrap();
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A thread local may hold the handles of threads.
fn main() {
fn start(result: u8) {
thread_local! {
use std::cell::RefCell;
use std::thread::{self, JoinHandle};
}
}
}
