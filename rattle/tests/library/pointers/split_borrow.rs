




    *third += 1;
    drop(first);
    drop(second);
    drop(third);
    let (mut first, rest) = RefMut::map_split(cell.borrow_mut(), |it| (&mut it.0, &mut it.1));
    let (mut second, mut third) = RefMut::map_split(rest, |it| (&mut it.0, &mut it.1));
    let can_read = cell.try_borrow().is_ok();
    let cell = RefCell::new((1, (2, 3)));
    println!("{:?}", cell.borrow());
    println!("{} {}", can_read, cell.try_borrow_mut().is_ok());
    report(&cell);
    report(&cell);
    report(&cell);
    std::mem::swap(&mut *first, &mut *second);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
fn report(cell: &RefCell<(u32, (u32, u8))>) {
use std::cell::{RefCell, RefMut};
}
}
