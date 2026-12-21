// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::cell::Cell;
use std::thread;

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        let late = LOUD.try_with(|it| it.0);
        println!("{:?} {}", late, late.unwrap_err());
