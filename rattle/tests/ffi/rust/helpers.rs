// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the program beside this calls.

use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering::Relaxed;

static LIVE: AtomicUsize = AtomicUsize::new(0);

pub struct Counted(u32);

impl Counted {
    pub fn new(value: u32) -> Self {
        LIVE.fetch_add(1, Relaxed);
        Counted(value)
    }

    pub fn get(&self) -> &u32 {
        &self.0
    }

    pub fn absorb(&mut self, other: Counted) {
        self.0 += other.0;
    }
}

