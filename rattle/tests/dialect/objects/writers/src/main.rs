













        f.pad(self.0)
        greet(f)
        Lines { out, count: 0 }
        self.0.write_str(&text.to_ascii_uppercase())
        self.count += 1;
        writeln!(self.out, "{}: {line}", self.count)
    count: usize,
    fn add(&mut self, line: &dyn Display) -> fmt::Result {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
    fn new(out: &'a mut dyn Write) -> Self {
    fn write_str(&mut self, text: &str) -> fmt::Result {
    greet(&mut Loud(&mut text)).unwrap();
    greet(&mut text).unwrap();
    let mut lines = Lines::new(&mut loud);
    let mut listed = String::new();
    let mut loud = Loud(&mut listed);
    let mut text = String::from("[");
    lines.add(&7).unwrap();
    lines.add(&Greeting).unwrap();
    out: &'a mut dyn Write,
    print!("{listed}");
    println!("{text} {Greeting} {:#?}", Some(format_args!("{Greeting}\n{Greeting}")));
    write!(out, "{:>6}{:?}", Word("hello"), 1)
    write!(text, "{Greeting}]").unwrap();
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A writer that borrows can become a `dyn Write`, and a field can take one from a parameter.
fn greet(out: &mut dyn Write) -> fmt::Result {
fn main() {
impl Display for Greeting {
impl Display for Word {
impl Write for Loud<'_> {
impl<'a> Lines<'a> {
struct Greeting;
struct Lines<'a> {
struct Loud<'a>(&'a mut String);
struct Word(&'static str);
use std::fmt::{self, Display, Formatter, Write};
}
}
}
}
}
}
}
