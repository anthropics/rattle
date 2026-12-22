








        &SPECK => 0,
        (None | Some(Level::LOW), _) => 0,
        (Some(Level::HIGH), false) => 1,
        (Some(Level::HIGH), true) => 2,
        Shape::Circle(radius) => *radius,
    assert!(height(Some(Level::HIGH), false) == 1);
    assert!(height(Some(Level::HIGH), true) == 2);
    assert!(height(Some(Level::LOW), true) == 0);
    assert!(radius(&Shape::Circle(3)) == 3);
    assert!(radius(&Shape::Point) == 0);
    Circle(u8),
    match (level, is_doubled) {
    match shape {
    Point,
    }
    }
#[derive(PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A constant's arm helps to make a `match` complete, if the constant is written as a variant.
/// The enum is hidden in another crate.
const DOT: Shape = Shape::Point;
const SPECK: Shape = DOT;
enum Shape {
fn height(level: Option<Level>, is_doubled: bool) -> u8 {
fn main() {
fn radius(shape: &Shape) -> u8 {
use levels::Level;
}
}
}
}
