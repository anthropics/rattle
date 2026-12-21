// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A search's key may borrow from the element.

fn main() {
    let names = ["ant", "bee", "cat", "dog"].map(|name| (name.to_string(), name.len()));
    for name in ["bee", "cow"] {
        println!("{:?}", names.binary_search_by_key(&name, |entry| entry.0.as_str()));
