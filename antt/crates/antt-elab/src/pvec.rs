// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A persistent vector. A clone copies a short spine (one pointer per `CHUNK` entries) and
//! shares the chunks; a `push` or `set` after a clone copies at most one chunk. It only grows:
//! there is no removal, so equal contents always have equal chunks (the derived `==` relies on it).

use std::rc::Rc;

/// Entries per chunk.
const CHUNK: usize = 64;

/// A vector of `T` whose clones share storage (see the module comment).
#[derive(Clone, PartialEq, Eq)]
pub struct PVec<T> {
    /// chunks of exactly `CHUNK` entries, except the last, which has between 1 and `CHUNK`
    chunks: Vec<Rc<Vec<T>>>,
    len: usize,
}

impl<T> Default for PVec<T> {
    fn default() -> Self {
        PVec {
            chunks: Vec::new(),
            len: 0,
        }
    }
}

impl<T> PVec<T> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn get(&self, i: usize) -> Option<&T> {
        self.chunks.get(i / CHUNK)?.get(i % CHUNK)
    }

    pub fn iter(&self) -> impl Iterator<Item = &T> + '_ {
        self.chunks.iter().flat_map(|c| c.iter())
    }
}

impl<T: Clone> PVec<T> {
    /// Append `x`; its index is the length before.
    pub fn push(&mut self, x: T) {
        match self.chunks.last_mut() {
            Some(last) if last.len() < CHUNK => match Rc::get_mut(last) {
                Some(own) => own.push(x),
                // shared: one copy, with room to grow but never past a chunk
                None => {
                    let room = (last.len() + 1).next_power_of_two().min(CHUNK);
                    let mut copy = Vec::with_capacity(room);
                    copy.extend_from_slice(last);
                    copy.push(x);
                    *last = Rc::new(copy);
                }
            },
            _ => self.chunks.push(Rc::new(vec![x])),
        }
        self.len += 1;
    }

    /// Overwrite entry `i`.
    ///
    /// # Panics
    /// If `i` is not below the length.
    pub fn set(&mut self, i: usize, x: T) {
        assert!(i < self.len, "an index within the vector");
        Rc::make_mut(&mut self.chunks[i / CHUNK])[i % CHUNK] = x;
    }
}

impl<T> std::ops::Index<usize> for PVec<T> {
    type Output = T;
