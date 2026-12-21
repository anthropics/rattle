// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lock passes a hole's options on to its value.

use std::fmt::Debug;
use std::sync::{Arc, LazyLock, Mutex, OnceLock, RwLock};

fn show(lock: &impl Debug) {
    println!("{lock:?} {lock:02x?} {lock:#?}");
}

fn main() {
    let (mutex, rw_lock) = (Mutex::new(vec![10u8]), RwLock::new(255u8));
    show(&mutex);
