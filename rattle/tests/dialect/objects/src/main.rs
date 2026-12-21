// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer to a `dyn` has the library's traits that the `dyn` has.

use std::error::Error;
use std::fmt::{self, Debug, Display};
use std::io::Write;
use std::iter::Peekable;

trait Shape: Debug + Display {
    fn area(&self) -> u32;
}

#[derive(Debug)]
struct Square(u32);

impl Display for Square {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{0} by {0}", self.0)
    }
}

impl Shape for Square {
    fn area(&self) -> u32 {
        self.0 * self.0
    }
}

#[derive(Debug)]
struct Scene<'a> {
    owned: Vec<Box<dyn Shape>>,
    shared: &'a (dyn Shape + Sync),
}

fn shows() {
    let square = Square(2);
    let scene = Scene { owned: vec![Box::new(Square(3))], shared: &square };
    println!("{scene:?}, {}, {}", scene.shared, Shape::area(scene.shared));
}

trait Digit: Debug + PartialEq<u8> {}

impl Digit for u8 {}

fn shows_with_more_bounds() {
    let movable: Box<dyn Debug + Send + Unpin> = Box::new(Square(4));
    let digit: &dyn Digit = &5u8;
    println!("{movable:?}, {digit:?}");
}

