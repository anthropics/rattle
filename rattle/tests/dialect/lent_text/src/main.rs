// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::fmt::{self, Write};

type Text<'a> = &'a str;
type Both<'a> = (&'a str, &'a str);

fn write_size<const N: usize>(out: &mut String) -> fmt::Result {
    write!(out, "{} {N} {N:N$}", 1)
}

fn main() {
