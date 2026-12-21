




    assert!(Some(&Alone::Three).map(discriminant) == Some(discriminant(&Alone::Three)));
    assert!(Some(&Written::Five).map(discriminant) != Some(&Written::Seven).map(discriminant));
    Five = 5,
    Seven = 7,
    Three = 3,
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `mem::discriminant` as a closure, where the numbers aren't the variants' places.
enum Alone {
enum Written {
fn main() {
use std::mem::discriminant;
}
}
}
