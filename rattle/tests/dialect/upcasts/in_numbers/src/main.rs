









    One = count(&[SQUARE]) as isize,
    println!("{} {} {}", size_of::<Sides>(), Kind::One as u8, Kind::Three as u8);
    shapes.len()
    Three = count(&[SQUARE, SQUARE, SQUARE]) as isize,
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A length or a discriminant may have an upcast.
const fn count(shapes: &[&dyn Shape]) -> usize {
const SQUARE: &dyn Square = &1u8;
enum Kind {
fn main() {
impl Shape for u8 {}
impl Square for u8 {}
struct Sides([u8; count(&[SQUARE, SQUARE])]);
trait Shape {}
trait Square: Shape {}
}
}
}
