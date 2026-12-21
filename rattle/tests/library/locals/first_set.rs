// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::cell::{Cell, RefCell};
use std::thread;

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}
