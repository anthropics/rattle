// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How the operands of a comparison or a range get their types.

use std::ops::Range;

struct Even;

impl PartialEq<Even> for u8 {
    fn eq(&self, _: &Even) -> bool {
        self % 2 == 0
    }
}

fn types_come_later() {
    let mut seen = Vec::new();
    for word in ["a", "b", "a"] {
        if !seen.iter().any(|it| it == word) {
            seen.push(word.to_string());
        }
    }
    assert!(seen.len() == 2);

    let is_first = |word| word == "a";
    assert!(is_first(seen.remove(0)));
}

fn orders_coerce(bytes: &[u8], text: &str) {
    assert!(bytes < b"m");
    assert!(text < &String::from("m"));
    assert!(&bytes.len() < &&4);
}

/// The closure's parameter keeps its argument's type.
fn orders_coerce_a_closures_result(text: &str) {
    fn if_thin<T>(it: T) -> T {
