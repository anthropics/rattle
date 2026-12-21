// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Roman numerals.

use crate::tools::curves::offset;
use crate::tools::vector::V;
use std::f64::consts::TAU;

const HOURS: [&str; 12] = [
    "XII", "I", "II", "III", "IIII", "V", "VI", "VII", "VIII", "IX", "X", "XI",
];

/// Whether there is ink at a place. The text is centered, and y runs from -1 up to 1.
fn inked(text: &str, x: f64, y: f64) -> bool {
    let width = |letter: u8| if letter == b'I' { 0.42 } else { 0.84 };
    let mut x = x + text.bytes().map(width).fold(0.0, |sum, it| sum + it) / 2.0;
    for letter in text.bytes() {
        if 0.0 <= x && x < width(letter) && y.abs() < 1.0 {
            // Each letter is a thick stroke, its thin reflection, and serifs.
            let slant = match letter {
                b'V' => 0.12 * (y + 1.0),
