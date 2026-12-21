// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's own `Index` uses no `Deref` to a slice or text, so that decides no literal, and needn't hold.

use std::ops::{Deref, Index, IndexMut};

struct Samples<T>(Vec<T>);

impl Deref for Samples<u8> {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl<T> Index<usize> for Samples<T> {
    type Output = T;

    fn index(&self, at: usize) -> &T {
        &self.0[at]
    }
}

impl<T> IndexMut<usize> for Samples<T> {
    fn index_mut(&mut self, at: usize) -> &mut T {
        &mut self.0[at]
    }
}

struct Titled<T>(T, String);
