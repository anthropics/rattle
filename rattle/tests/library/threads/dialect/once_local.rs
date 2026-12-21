// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::cell::Cell;
use std::sync::{LazyLock, OnceLock};

fn main() {
    let mut once: OnceLock<Cell<u8>> = OnceLock::new();
    println!("{:?}", once.get_mut());
    once.get_or_init(|| Cell::new(1)).set(2);
    *once.get_mut().unwrap().get_mut() += 1;
