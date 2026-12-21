






    format!("{value} {value:?}")
    let boxed = Box::pin(String::from("a"));
    let copy = boxed.clone();
    println!("{:>4}|{:#?}", Pin::new(&5u8), Box::pin(Point { x: 1 }).clone());
    println!("{} {}", both(boxed), copy.len());
    println!("{}", both(Pin::<Box<u8>>::default()));
    println!("{}", both(Pin::new(&7u8)));
    x: u8,
#[derive(Clone, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A pinned pointer shows, and a pinned box clones, what it points to.
fn both<T: Debug + Display>(value: T) -> String {
fn main() {
struct Point {
use std::fmt::{Debug, Display};
use std::pin::Pin;
}
}
}
