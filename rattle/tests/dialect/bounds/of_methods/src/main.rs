// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pointers and ranges as bounds of a trait's generic methods, which are called through a bound.

use std::cell::RefCell;
use std::ops::Deref;
use std::ops::DerefMut;
use std::ops::RangeBounds;
use std::rc::Rc;
use std::sync::Mutex;

trait Store {
    fn read<P: Deref<Target = u8>>(&self, from: P) -> u8;
    fn write<P: DerefMut<Target = u8>>(&self, to: P);
    fn cut<R: RangeBounds<usize>>(&mut self, range: R) -> usize;
}

struct Bytes(Vec<u8>);

impl Store for Bytes {
    fn read<P: Deref<Target = u8>>(&self, from: P) -> u8 {
        *from
    }

    fn write<P: DerefMut<Target = u8>>(&self, mut to: P) {
        *to = self.0.len() as u8;
    }

    fn cut<R: RangeBounds<usize>>(&mut self, range: R) -> usize {
        self.0.drain(range).count()
    }
}

/// Its lifetime has two parts.
struct Lent<'a, T>(&'a T);
