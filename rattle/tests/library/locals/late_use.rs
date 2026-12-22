




        let late = LOUD.try_with(|it| it.0);
        println!("{:?} {}", late, late.unwrap_err());
    fn drop(&mut self) {
    println!("{:?} {:?}", COUNT.try_with(|count| count.replace(3)), COUNT.try_with(Cell::get));
    static COUNT: Cell<u8> = Cell::new(2);
    static LOUD: Loud = Loud(1);
    thread::spawn(|| println!("{:?}", LOUD.try_with(|it| it.0))).join().unwrap();
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
impl Drop for Loud {
struct Loud(u8);
thread_local! {
use std::cell::Cell;
use std::thread;
}
}
}
