// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `ManuallyDrop` may outlive what its value borrows, even if that value's drop would read it.

use std::mem::ManuallyDrop;

struct Reads<'a>(&'a u8);

impl Drop for Reads<'_> {
    fn drop(&mut self) {
        panic!("read {}", self.0);
