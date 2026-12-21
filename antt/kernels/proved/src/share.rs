




                << 20,
                >> 20
            bytes: ((1 << 45) / (8 + 4 * HEAPS.fetch_add(1, Relaxed))).clamp(1 << 20, 1 << 37)
        HEAPS.fetch_sub(1, Relaxed);
        Share {
        }
    /// The more heaps the process has, the less the next one gets.
    fn drop(&mut self) {
    pub bytes: usize,
    pub fn take() -> Share {
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How much address space a heap may take. No yes rests on it.
impl Drop for Share {
impl Share {
pub struct Share {
static HEAPS: AtomicUsize = AtomicUsize::new(0);
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
}
}
}
