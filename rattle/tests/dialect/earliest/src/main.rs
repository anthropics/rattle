







        other.due.cmp(&self.due)
        self.due == other.due
        Some(self.cmp(other))
    assert!(jobs.pop().unwrap().name == 2);
    due: u32,
    fn cmp(&self, other: &Self) -> Ordering {
    fn eq(&self, other: &Self) -> bool {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
    jobs.push(Job { due: 2, name: 2 });
    jobs.push(Job { due: 5, name: 1 });
    jobs.push(Job { due: 9, name: 3 });
    let mut jobs = BinaryHeap::new();
    name: u8,
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A lawful order in a heap. `specs/Impls.antt` has that order, and `proofs/Impls.antt` its laws.
fn main() {
impl Eq for Job {}
impl Ord for Job {
impl PartialEq for Job {
impl PartialOrd for Job {
struct Job {
use std::cmp::Ordering;
use std::lang::rust::native::{BinaryHeap, Eq, Ord, PartialEq, PartialOrd};
}
}
}
}
}
