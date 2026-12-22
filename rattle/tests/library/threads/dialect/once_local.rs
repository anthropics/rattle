



    (args.next(), raw.next());
    *once.get_mut().unwrap().get_mut() += 1;
    lazy.set(lazy.get() + 1);
    let (mut args, mut raw) = (std::env::args(), std::env::args_os());
    let lazy = LazyLock::new(|| Cell::new(4));
    let left = args.len() - 1;
    let mut once: OnceLock<Cell<u8>> = OnceLock::new();
    once.get_or_init(|| Cell::new(1)).set(2);
    println!("{:?} {:?} {:?}", once, once.clone(), once.set(Cell::new(9)));
    println!("{:?}", once.get_mut());
    println!("{lazy:?}");
    println!("{} {}", args.size_hint() == (left, Some(left)), raw.size_hint() == (left, Some(left)));
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
use std::cell::Cell;
use std::sync::{LazyLock, OnceLock};
}
