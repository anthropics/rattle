// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A drop needs nothing of an associated type that no field has, so a borrow in it may have ended.

struct Reads<'a>(&'a u8);

impl Drop for Reads<'_> {
    fn drop(&mut self) {
        assert!(*self.0 == 0);
    }
}

trait Tagged {
    type Guard;
}
