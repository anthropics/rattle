// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dialect's comparisons owe no laws, so each of these is proved safe with no ghost line.

mod tight;

use std::cell::Cell;
use std::cmp::{self, Ordering, Reverse};
use std::collections::{BTreeMap, BinaryHeap, HashMap};
use tight::Tight;

/// Its order disagrees with its equality.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Job {
    cost: u32,
    id: u32,
}

impl Ord for Job {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cost.cmp(&other.cost)
    }
}

impl PartialOrd for Job {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq<u32> for Job {
    fn eq(&self, id: &u32) -> bool {
        self.id == *id
    }
}

impl PartialEq<Job> for u64 {
    fn eq(&self, job: &Job) -> bool {
        *self == job.cost as u64
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Tree {
    Leaf(Tight),
    Branch(Vec<Tree>),
}

struct Padded<T, const N: usize>(T);

impl<T: PartialEq, const N: usize, const M: usize> PartialEq<Padded<T, M>> for Padded<T, N> {
    fn eq(&self, other: &Padded<T, M>) -> bool {
        self.0 == other.0
    }
}

fn across<A: PartialEq<B>, B>(one: A, other: B) -> bool {
    one == other
}

mod tightened {
    use std::lang::rust::native::{Eq, Ord, PartialEq, PartialOrd};

    #[derive(PartialEq, Eq, PartialOrd, Ord)]
