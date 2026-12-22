










        collection: String::new(),
        last: 'x',
        self.extend(Some(item));
    by_bound(&mut words, vec![String::from("b")]);
    by_impl(&mut words, String::from("c"));
    collection
    collection.extend([item]);
    collection.extend(items);
    collection.extend(items);
    collection: C,
    fn put(&mut self, item: T) {
    holder.collection.extend(Some(holder.last));
    last: T,
    let (queue, list): (VecDeque<u8>, LinkedList<u8>) = (by_item(0..3), by_item(3..5));
    let mut collection = C::default();
    let mut holder = Holder {
    let mut words = vec![String::from("a")];
    println!("{queue:?} {list:?}");
    println!("{words:?}");
    println!("{}", holder.collection);
    words.put(String::from("d"));
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Generic code names `Extend` with no other bound on the items.
fn by_bound<T, C: Extend<T>>(collection: &mut C, items: Vec<T>) {
fn by_impl<T>(collection: &mut impl Extend<T>, item: T) {
fn by_item<I: Iterator, C: Extend<I::Item> + Default>(items: I) -> C {
fn main() {
impl<T> Bag<T> for Vec<T> {}
struct Holder<T, C: Extend<T>> {
trait Bag<T>: Extend<T> + Sized {
use std::collections::{LinkedList, VecDeque};
}
}
}
}
}
}
