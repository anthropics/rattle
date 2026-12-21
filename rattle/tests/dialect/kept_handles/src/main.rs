// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread local may hold the handles of threads.

use std::cell::RefCell;
use std::thread::{self, JoinHandle};

thread_local! {
    static PENDING: RefCell<Vec<JoinHandle<u8>>> = RefCell::new(Vec::new());
}

