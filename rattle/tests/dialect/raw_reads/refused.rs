// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::ptr::{self, NonNull};

type Pair = Box<(u8, u8)>;

fn beside_the_receiver(all: &mut Vec<usize>, other: *const &mut Vec<usize>) {
    all.push(all.len() + unsafe { other.read() }.len());
}

fn from_the_receiver(all: &mut &mut Vec<usize>) {
    all.push(unsafe { std::mem::transmute_copy::<_, &mut &mut Vec<usize>>(&all) }.len());
}

fn between_two_borrows(pair: &mut Pair, other: *const Pair) -> bool {
    let first = &mut pair.0;
    let is_there = unsafe { other.as_ref() }.is_some();
    let second = &mut pair.1;
