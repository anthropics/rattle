// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant's arm helps to make a `match` complete, if the constant is written as a variant.

use levels::Level;

#[derive(PartialEq)]
enum Shape {
    Point,
    Circle(u8),
}

const DOT: Shape = Shape::Point;

const SPECK: Shape = DOT;

fn radius(shape: &Shape) -> u8 {
    match shape {
        &SPECK => 0,
        Shape::Circle(radius) => *radius,
