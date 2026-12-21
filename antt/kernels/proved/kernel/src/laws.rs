// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The equations that a binding has to satisfy, by conversion. They determine each operation at literals.
//!
//! A law is written `left=right` and then its sort: N numbers, O orderings, C characters, T texts, U `Type 0`. Every other
//! letter is one of `letter`'s, and letters in a row are an application.
use crate::prelude::*;

/// A letter's kind, type and number. Kinds: 0 a variable, 1 that numeral, 2 that constructor, 3 that operation, 4 any closed
/// term that the item leads to, 5 U+0000. The digits of a type, from the lowest, are the sorts of the arguments and of the
/// result: 1 to 5 as above, 6 for N → N, 7 for N → N → N.
pub fn letter(ch: u8) -> (u8, u64, u64) {
    match ch {
        b'0' => (2, 1, 0),
        b'1' => (1, 1, 1),
        b'2' => (1, 1, 2),
        b'3' => (1, 1, 3),
        b'4' => (1, 1, 4),
        b'5' => (1, 1, 128),
        b'6' => (1, 1, 2048),
        b'7' => (1, 1, 65536),
        b'8' => (1, 1, 55296),
        b'9' => (1, 1, 57343),
        b'x' => (0, 1, 0),
        b'y' => (0, 1, 0),
        b'z' => (0, 1, 0),
        b'w' => (0, 1, 0),
        b'o' => (0, 2, 0),
        b'p' => (0, 2, 0),
        b'c' => (0, 3, 0),
        b'd' => (0, 3, 0),
        b's' => (0, 4, 0),
        b't' => (0, 4, 0),
        b'$' => (1, 1, 1114112),
        b'S' => (2, 11, 1),
        b'<' => (2, 2, 0),
        b'~' => (2, 2, 1),
        b'>' => (2, 2, 2),
        b'e' => (2, 4, 0),
        b':' => (2, 443, 1),
        b'+' => (3, 111, 1),
        b'*' => (3, 111, 2),
        b'-' => (3, 111, 3),
        b'/' => (3, 111, 4),
        b'%' => (3, 111, 5),
        b'?' => (3, 211, 6),
        b'^' => (3, 111, 7),
        b'm' => (3, 111, 8),
        b'M' => (3, 111, 9),
        b'&' => (3, 111, 10),
        b'|' => (3, 111, 11),
        b'X' => (3, 111, 12),
        b'L' => (3, 111, 13),
        b'R' => (3, 111, 14),
        b'G' => (3, 11, 15),
        b'W' => (3, 13, 16),
        b'a' => (3, 444, 17),
        b'l' => (3, 14, 18),
        b'n' => (3, 14, 19),
        b'!' => (3, 244, 20),
        b'@' => (3, 314, 21),
        b'#' => (3, 4114, 22),
        b'f' => (3, 144, 23),
        b'h' => (4, 11111, 0),
        b'D' => (4, 111176, 0),
        b'Z' => (4, 11, 0),
        b'F' => (4, 111, 0),
        b'H' => (4, 111, 0),
        b'P' => (4, 51, 0),
