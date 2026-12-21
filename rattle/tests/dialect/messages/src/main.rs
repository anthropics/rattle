// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Panics in the way that its argument names.

use std::cell::RefCell;
use std::collections::HashMap;

fn main() {
    let way = std::env::args().nth(1).unwrap();
    let mut bytes = vec![1u8, 0];
    let cell = RefCell::new(0u8);
    let _reader = cell.borrow();

    let value = match way.as_str() {
        "add" => bytes[0] + 255,
        "borrow" => *cell.borrow_mut(),
