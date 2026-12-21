





        COUNT.with(|_| ());
        COUNT.with(|_| ());
        COUNT.with(|count| println!("{}", unsafe { *count.get() }));
        REPORTER.with(|_| ());
        REPORTER.with(|_| ());
    assert!(!needs_drop::<UnsafeCell<u32>>() && needs_drop::<UnsafeCell<String>>());
    first.join().unwrap();
    fn drop(&mut self) {
    let first = thread::spawn(|| {
    let second = thread::spawn(|| {
    second.join().unwrap();
    static COUNT: UnsafeCell<u32> = const { UnsafeCell::new(7) };
    static REPORTER: Reporter = const { Reporter };
    }
    });
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A thread local with nothing to drop is still there for another's destructor.
fn main() {
impl Drop for Reporter {
struct Reporter;
thread_local! {
use std::cell::UnsafeCell;
use std::mem::needs_drop;
use std::thread;
}
}
}
