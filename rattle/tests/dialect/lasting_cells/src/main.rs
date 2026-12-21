// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread local with nothing to drop is still there for another's destructor.

use std::cell::UnsafeCell;
use std::mem::needs_drop;
use std::thread;

struct Reporter;

impl Drop for Reporter {
    fn drop(&mut self) {
        COUNT.with(|count| println!("{}", unsafe { *count.get() }));
    }
}

thread_local! {
