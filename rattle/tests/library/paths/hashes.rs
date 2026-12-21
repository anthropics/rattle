// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hasher gets the same bytes from two paths only if they are equal.

use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::Path;

fn hash(first: &str, second: &str) -> u64 {
    let mut hasher = DefaultHasher::new();
    Path::new(first).hash(&mut hasher);
    Path::new(second).hash(&mut hasher);
    hasher.finish()
