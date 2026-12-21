



    let (name, other) = (Name(String::from("a")), Some(Name(String::from("bc"))));
    let first = move || len(&name) + other.as_ref().map_or(0, len);
    let outer = move || second() + 1;
    let second = first.clone();
    name.0.len()
    println!("{} {} {}", first(), outer.clone()(), outer());
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A closure is cloned by its captures, when one of them derives `Clone` and isn't `Copy`.
fn len(name: &Name) -> usize {
fn main() {
struct Name(String);
}
}
