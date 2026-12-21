// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound in parentheses, a tuple after `pub`, a macro after `impl`, and `S { a, .. } = s`.

#[derive(Clone, Copy)]
struct Point {
    x: u8,
    y: u8,
}

struct Labeled(pub (crate::Point, u8));

macro_rules! point {
    () => {
        Point
    };
}

