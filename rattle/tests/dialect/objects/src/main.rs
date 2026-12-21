























        f.write_str("hidden")
        return Err("empty".into());
        self.0 * self.0
        write!(f, "{0} by {0}", self.0)
    fn area(&self) -> u32 {
    fn area(&self) -> u32;
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    greet(&mut std::io::stdout());
    if text.is_empty() {
    items.nth(2)
    iterates();
    let digit: &dyn Digit = &5u8;
    let movable: Box<dyn Debug + Send + Unpin> = Box::new(Square(4));
    let mut source: Box<dyn Source> = Box::new(0..9);
    let scene = Scene { owned: vec![Box::new(Square(3))], shared: &square };
    let secret: Box<dyn Secret> = Box::new(1u8);
    let square = Square(2);
    Ok(text.parse::<u8>()?)
    owned: Vec<Box<dyn Shape>>,
    println!("{:?}", Reader(source.peekable()).0.next());
    println!("{:?}, {:?}", parse(""), parse("7"));
    println!("{:?}, {:?}", source.next(), third(&mut (4..9)));
    println!("{movable:?}, {digit:?}");
    println!("{scene:?}, {}, {}", scene.shared, Shape::area(scene.shared));
    println!("{secret:?}");
    shared: &'a (dyn Shape + Sync),
    shows();
    shows_with_more_bounds();
    writeln!(out, "hello").unwrap();
    }
    }
    }
    }
#[derive(Debug)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A pointer to a `dyn` has the library's traits that the `dyn` has.
/// Proofs can't state this one's `dyn`, which doesn't matter while nothing uses it.
/// This lacks `Debug`, so its box may have an impl of its own.
fn greet(out: &mut dyn Write) {
fn iterates() {
fn main() {
fn parse(text: &str) -> Result<u8, Box<dyn Error + Send + Sync>> {
fn shows() {
fn shows_with_more_bounds() {
fn third(items: &mut dyn Iterator<Item = u8>) -> Option<u8> {
impl Debug for Box<dyn Secret> {
impl Digit for u8 {}
impl Display for Square {
impl Secret for u8 {}
impl Shape for Square {
impl Source for std::ops::Range<u8> {}
struct Reader(Peekable<Box<dyn Source>>);
struct Scene<'a> {
struct Square(u32);
trait Digit: Debug + PartialEq<u8> {}
trait Extension: Iterator {}
trait Secret {}
trait Shape: Debug + Display {
trait Source: Iterator<Item = u8> {}
use std::error::Error;
use std::fmt::{self, Debug, Display};
use std::io::Write;
use std::iter::Peekable;
}
}
}
}
}
}
}
}
}
}
}
}
