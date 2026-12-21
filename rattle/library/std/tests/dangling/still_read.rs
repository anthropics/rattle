// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a `ManuallyDrop` borrows has to last while anything can still read it.

use std::mem::ManuallyDrop;

struct Reads<'a>(&'a u8);

impl Drop for Reads<'_> {
    fn drop(&mut self) {
        assert!(*self.0 == 1);
    }
}

struct Peeks<'a>(ManuallyDrop<Reads<'a>>);

impl Drop for Peeks<'_> {
    fn drop(&mut self) {
        assert!(*(*self.0).0 == 1);
    }
