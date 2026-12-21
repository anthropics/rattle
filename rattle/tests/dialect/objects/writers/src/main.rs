// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A writer that borrows can become a `dyn Write`, and a field can take one from a parameter.

use std::fmt::{self, Display, Formatter, Write};

struct Loud<'a>(&'a mut String);

impl Write for Loud<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.write_str(&text.to_ascii_uppercase())
    }
}

struct Word(&'static str);

impl Display for Word {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad(self.0)
    }
}

struct Greeting;

impl Display for Greeting {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        greet(f)
    }
}

fn greet(out: &mut dyn Write) -> fmt::Result {
    write!(out, "{:>6}{:?}", Word("hello"), 1)
