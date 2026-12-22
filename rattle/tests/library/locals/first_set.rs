




        println!("drop {}", self.0);
    fn drop(&mut self) {
    static FIXED: RefCell<Loud> = const { RefCell::new(Loud(1)) };
    static FIXED_CELL: Cell<Loud> = const { Cell::new(Loud(2)) };
    static LAZY: RefCell<Loud> = RefCell::new(Loud(3));
    thread::spawn(|| FIXED.set(Loud(4))).join().unwrap();
    thread::spawn(|| FIXED_CELL.set(Loud(5))).join().unwrap();
    thread::spawn(|| LAZY.set(Loud(6))).join().unwrap();
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
impl Drop for Loud {
struct Loud(u8);
thread_local! {
use std::cell::{Cell, RefCell};
use std::thread;
}
}
}
