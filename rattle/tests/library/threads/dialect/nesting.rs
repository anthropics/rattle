// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scoped thread starts others in its scope, which waits for them all.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::thread::{self, Builder, Scope};
use std::time::Duration;

fn add_up<'scope>(scope: &'scope Scope<'scope, '_>, first: u32, last: u32, total: &'scope AtomicU32) {
    if first == last {
        total.fetch_add(first, Relaxed);
        return;
    }
    let middle = (first + last) / 2;
    scope.spawn(move || add_up(scope, first, middle, total));
    scope.spawn(move || add_up(scope, middle + 1, last, total));
}

fn hand_down<T: Send>(value: T) -> T {
    thread::scope(|scope| scope.spawn(move || scope.spawn(move || value).join().unwrap()).join().unwrap())
