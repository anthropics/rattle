





    // A component's end counts, and so does a path's.
    // These names are alike as polynomials in 0x9e37_79b9_7f4a_7c15, modulo 2^64.
    hasher.finish()
    let mut hasher = DefaultHasher::new();
    Path::new(first).hash(&mut hasher);
    Path::new(second).hash(&mut hasher);
    println!("{}", hash("/", "") == hash("", "/"));
    println!("{}", hash("/usr//lib/./a/", "") == hash("/usr/lib/a", ""));
    println!("{}", hash("a/b", "c") == hash("a", "b/c"));
    println!("{}", hash("a/bc", "") == hash("ab/c", ""));
    println!("{}", hash("xacaaaaaaeacdafia", "") == hash("xeameabbeacaagaac", ""));
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A hasher gets the same bytes from two paths only if they are equal.
fn hash(first: &str, second: &str) -> u64 {
fn main() {
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::Path;
}
}
