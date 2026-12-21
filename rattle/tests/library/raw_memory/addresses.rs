// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What safe code does with a pointer's address.

use std::cell::{Cell, UnsafeCell};
use std::collections::HashSet;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::ptr::{self, NonNull};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Link(Option<NonNull<u32>>);

#[derive(Debug, Default)]
struct Node {
    value: UnsafeCell<u8>,
    next: *mut Node,
    previous: *const Node,
}

fn link(address: usize) -> Link {
    Link(NonNull::new(ptr::without_provenance_mut(address)))
}

fn compared() {
    let (low, high) = (link(8), link(12));
    println!("{} {} {:?} {:?}", low == link(8), low == high, low.cmp(&high), high.partial_cmp(&low));
    println!("{}", HashSet::from([low, high, link(8), link(0)]).len());

    let mut number = 0u32;
    println!("{}", NonNull::from_ref(&number) == NonNull::from_mut(&mut number));

    let (mut one, mut other) = (DefaultHasher::new(), DefaultHasher::new());
    ptr::hash(ptr::without_provenance::<u32>(8), &mut one);
    low.0.unwrap().hash(&mut other);
    println!("{}", one.finish() == other.finish());
}

/// How many answers differ from a search's.
fn wrong_offsets<T>() -> usize {
