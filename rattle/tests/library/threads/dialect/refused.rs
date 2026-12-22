





        let copy = Arc::clone(&shared);
        let refused = Builder::new().stack_size(TOO_LARGE).spawn_scoped(scope, move || *copy);
        let started = Builder::new().name("after".to_string()).spawn_scoped(scope, || *shared);
        println!("{} {}", refused.is_err(), Arc::strong_count(&shared));
        println!("{}", started.unwrap().join().unwrap());
    let copy = Arc::clone(&shared);
    let refused = Builder::new().stack_size(TOO_LARGE).spawn(move || *copy);
    let shared = Arc::new(7);
    println!("{:?} {}", refused.unwrap_err().kind(), Arc::strong_count(&shared));
    thread::scope(|scope| {
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! No host has room for these stacks, so each spawn is refused and drops its closure.
const TOO_LARGE: usize = 1 << 62;
fn main() {
use std::sync::Arc;
use std::thread::{self, Builder};
}
