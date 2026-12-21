// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tables that several threads fill and read at once, with no lock: cells by number, each written once.

use crate::appended::Appended;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, OnceLock};

const LEAF: usize = 1 << 10;
const SHELF: usize = 1 << 10;
const TOP: usize = 1 << 12;
type Cells<T> = OnceLock<Box<[T]>>;

fn cells<T: Default>(n: usize) -> Box<[T]> {
    std::iter::repeat_with(T::default).take(n).collect()
}

/// A cell for every number. Room is made for 1,024 of them when the first is written.
pub(crate) struct Sparse<T>(Cells<Cells<Cells<T>>>);

impl<T> Default for Sparse<T> {
    fn default() -> Sparse<T> {
        Sparse(OnceLock::new())
    }
}

impl<T: Default> Sparse<T> {
    #[inline]
    pub(crate) fn get(&self, n: u32) -> Option<&T> {
        let n = n as usize;
        Some(&self.0.get()?[n / LEAF / SHELF].get()?[n / LEAF % SHELF].get()?[n % LEAF])
    }

    pub(crate) fn at(&self, n: u32) -> &T {
        let n = n as usize;
        let shelf = &self.0.get_or_init(|| cells(TOP))[n / LEAF / SHELF];
        let leaf = &shelf.get_or_init(|| cells(SHELF))[n / LEAF % SHELF];
        &leaf.get_or_init(|| cells(LEAF))[n % LEAF]
    }
}

/// A table from numbers to numbers.
#[derive(Default)]
pub(crate) struct Numbers(Sparse<AtomicU32>);

impl Numbers {
    #[inline]
    pub(crate) fn get(&self, n: u32) -> Option<u32> {
        self.0.get(n)?.load(Ordering::Acquire).checked_sub(1)
    }

    pub(crate) fn set(&self, n: u32, to: u32) {
        self.0.at(n).store(to + 1, Ordering::Release);
    }

    /// The first one stays.
