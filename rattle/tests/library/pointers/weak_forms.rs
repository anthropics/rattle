// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::collections::HashMap;
use std::rc::{self, Rc};
use std::sync::{self, Arc};

struct Loud(u32);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

fn intern(table: &mut HashMap<String, sync::Weak<str>>, text: &str) -> Arc<str> {
    if let Some(found) = table.get(text).and_then(|weak| weak.upgrade()) {
        return found;
    }
    let made: Arc<str> = Arc::from(text);
    table.insert(String::from(text), Arc::downgrade(&made));
    made
}

fn text() {
    let mut table = HashMap::new();
    let (one, other) = (intern(&mut table, "a"), intern(&mut table, "a"));
    println!("{} {} {}", Arc::ptr_eq(&one, &other), Arc::strong_count(&one), Arc::weak_count(&one));
    drop((one, other));
