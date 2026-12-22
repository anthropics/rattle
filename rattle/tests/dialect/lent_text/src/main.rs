




        assert_eq!(len(&shown(format_args!("{n}"))), 1);
        assert_eq!(longest((&n.to_string(), "")), 1);
    // Each takes any lifetime for the one that its alias leaves out.
    assert_eq!(out.as_str(), "1 2  2");
    for n in 0..2 {
    let len = |text: Text| text.len();
    let longest = |both: Both<'_>| both.0.max(both.1).len();
    let mut out = String::new();
    let shown = |text: fmt::Arguments| text.to_string();
    write!(out, "{} {N} {N:N$}", 1)
    write_size::<2>(&mut out).unwrap();
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
fn write_size<const N: usize>(out: &mut String) -> fmt::Result {
type Both<'a> = (&'a str, &'a str);
type Text<'a> = &'a str;
use std::fmt::{self, Write};
}
}
