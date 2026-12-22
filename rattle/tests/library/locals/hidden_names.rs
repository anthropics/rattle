



    println!("{} {:?}", COUNT.replace(3), FIXED.try_with(Cell::get));
    static COUNT: Cell<u8> = Cell::new(2);
    static FIXED: Cell<u8> = const { Cell::new(4) };
#[allow(non_camel_case_types, dead_code)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The macro mustn't take this for the built-in type.
fn main() {
struct bool;
thread_local! {
use std::cell::Cell;
}
}
