// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How much address space a heap may take. No yes rests on it.
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static HEAPS: AtomicUsize = AtomicUsize::new(0);

pub struct Share {
    pub bytes: usize,
}

impl Share {
    /// The more heaps the process has, the less the next one gets.
