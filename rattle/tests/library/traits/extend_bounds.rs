// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code names `Extend` with no other bound on the items.

use std::collections::{LinkedList, VecDeque};

fn by_bound<T, C: Extend<T>>(collection: &mut C, items: Vec<T>) {
    collection.extend(items);
}

fn by_item<I: Iterator, C: Extend<I::Item> + Default>(items: I) -> C {
    let mut collection = C::default();
    collection.extend(items);
    collection
}

fn by_impl<T>(collection: &mut impl Extend<T>, item: T) {
    collection.extend([item]);
}

trait Bag<T>: Extend<T> + Sized {
    fn put(&mut self, item: T) {
        self.extend(Some(item));
    }
}
