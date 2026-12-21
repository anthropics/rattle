// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No host has room for these stacks, so each spawn is refused and drops its closure.

use std::sync::Arc;
use std::thread::{self, Builder};

const TOO_LARGE: usize = 1 << 62;

fn main() {
    let shared = Arc::new(7);
    let copy = Arc::clone(&shared);
