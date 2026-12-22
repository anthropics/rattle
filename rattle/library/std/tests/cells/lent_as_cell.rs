






        println!("dropped {}", self.0);
    Cell::from_mut(&mut owner).set(Loud(2));
    drops_each_value_once();
    first.set(second.get() * 10);
    fn drop(&mut self) {
    let cell = Cell::from_mut(&mut wide);
    let first = Cell::from_mut(&mut numbers[1]);
    let mut numbers = [1u16, 2, 3];
    let mut owner = Loud(1);
    let mut wide = u128::MAX;
    let place = std::ptr::from_mut(&mut wide);
    let second = first;
    println!("holds {}", owner.0);
    println!("{:?}", Cell::from_mut(&mut ()).replace(()));
    println!("{numbers:?}");
    println!("{} {}", cell.as_ptr() == place, cell.get());
    second.set(first.get() + 1);
    stays_in_place();
    writes_through_two_references();
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn drops_each_value_once() {
fn main() {
fn stays_in_place() {
fn writes_through_two_references() {
impl Drop for Loud {
struct Loud(u8);
use std::cell::Cell;
}
}
}
}
}
