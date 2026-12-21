








        println!("dropped {}", self.0);
        return found;
    drop((one, other));
    drop(owner);
    drop(owner);
    fn drop(&mut self) {
    if let Some(found) = table.get(text).and_then(|weak| weak.upgrade()) {
    let (one, other) = (intern(&mut table, "a"), intern(&mut table, "a"));
    let copy = weak.clone();
    let made: Arc<str> = Arc::from(text);
    let mut table = HashMap::new();
    let other = Arc::downgrade(&Arc::<[u8]>::from([1, 2, 3]));
    let owner: Arc<[u8]> = Arc::from([1, 2, 3]);
    let owner: Rc<[Loud]> = Rc::from(vec![Loud(1), Loud(2)]);
    let owner: Rc<str> = Rc::from("b");
    let seen = std::thread::spawn(move || (weak.upgrade(), weak.ptr_eq(&other), other.upgrade()));
    let weak = Rc::downgrade(&owner);
    let weak: rc::Weak<str> = Rc::downgrade(&owner);
    let weak: sync::Weak<[u8]> = Arc::downgrade(&owner);
    made
    println!("{:?} {} {}", copy.upgrade(), copy.strong_count(), copy.weak_count());
    println!("{:?} {}", weak.upgrade().map(|all| all.len()), Rc::weak_count(&owner));
    println!("{:?}", seen.join().unwrap());
    println!("{weak:?} {:?} {} {}", weak.upgrade(), weak.ptr_eq(&copy), weak.weak_count());
    println!("{} {} {}", Arc::ptr_eq(&one, &other), Arc::strong_count(&one), Arc::weak_count(&one));
    println!("{}", table.len());
    println!("{}", weak.upgrade().is_none());
    slices();
    table.insert(String::from(text), Arc::downgrade(&made));
    table.retain(|_, weak| weak.strong_count() > 0);
    text();
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn intern(table: &mut HashMap<String, sync::Weak<str>>, text: &str) -> Arc<str> {
fn main() {
fn slices() {
fn text() {
impl Drop for Loud {
struct Loud(u32);
use std::collections::HashMap;
use std::rc::{self, Rc};
use std::sync::{self, Arc};
}
}
}
}
}
