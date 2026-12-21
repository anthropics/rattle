// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::cell::{RefCell, RefMut};

fn report(cell: &RefCell<(u32, (u32, u8))>) {
    let can_read = cell.try_borrow().is_ok();
    println!("{} {}", can_read, cell.try_borrow_mut().is_ok());
}

fn main() {
    let cell = RefCell::new((1, (2, 3)));
    let (mut first, rest) = RefMut::map_split(cell.borrow_mut(), |it| (&mut it.0, &mut it.1));
