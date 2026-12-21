// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `count` returns on what an iterator has left, and what it drops.

use std::collections::{BTreeMap, BTreeSet, HashMap, LinkedList};

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

fn through_bound<I: Iterator>(items: I) -> usize {
    items.count()
}

fn owned() {
    let mut items = vec![Loud(1), Loud(2), Loud(3), Loud(4)].into_iter();
    items.next();
    items.next_back();
    println!("{}", items.count());

    let mut items = [Loud(5), Loud(6), Loud(7)].into_iter();
    items.next();
    println!("{}", items.count());
    println!("{}", Some(Loud(8)).into_iter().count());

    let mut vector = vec![Loud(9), Loud(10), Loud(11), Loud(12)];
    let mut drain = vector.drain(1..3);
    drain.next();
    println!("{} {}", drain.count(), vector.len());

    let map = HashMap::from([(Key(13), Loud(14))]);
    println!("{}", map.into_iter().count());
}

#[derive(PartialEq, Eq, Hash)]
struct Key(u8);

impl Drop for Key {
    fn drop(&mut self) {
        println!("drop key {}", self.0);
    }
}

fn texts() {
    for text in ["", "\n", "a", "a\n", "a\r\n\r\nb", "é\n日本\n\n"] {
        let mut indices = text.char_indices();
        indices.next();
        let mut lines = text.lines();
        lines.next_back();
