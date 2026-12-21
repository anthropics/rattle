// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lawful order in a heap. `specs/Impls.antt` has that order, and `proofs/Impls.antt` its laws.

use std::cmp::Ordering;
use std::lang::rust::native::{BinaryHeap, Eq, Ord, PartialEq, PartialOrd};

struct Job {
    due: u32,
    name: u8,
}

impl PartialEq for Job {
    fn eq(&self, other: &Self) -> bool {
        self.due == other.due
    }
}

impl Eq for Job {}
