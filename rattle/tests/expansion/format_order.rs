




















        f.write_str("loud")
        let shown = format!("{}", if i == 1 { continue } else { i });
        println!("drop loud");
        println!("drop number {}", self.0);
        println!("drop {}", self.1);
        println!("{shown}");
        self.0.set(self.0.get() + 1);
        write!(f, "shown {}", self.0.get())
        write!(f, "{}", self.0)
    1
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    for i in 0..3 {
    is_send(awaits(&mut text));
    let (width, digits) = (5, 1);
    let _ = write!(text, "{} {}", 1, one().await);
    let count = Cell::new(0);
    let mut text = String::new();
    let turns = Cell::new(2);
    println!("a constant is {}", LOUD);
    println!("{:>width$}|{:.digits$}|{}", 7, 2.25, format!("{width:<width$}|"));
    println!("{:?} {:?}", early(None), early(Some(1)));
    println!("{text}");
    println!("{text}");
    println!("{} {}", format!("{:>0$}|", turns.replace(turns.get() + 1)), turns.get());
    println!("{}", format!("{FIRST} {}", SECOND));
    println!("{}", format!("{}-{}", Counted(&count, 3), count.get()));
    println!("{}", format_args!("{} {}", Counted(&count, 4), { count.set(9); count.get() }));
    Some(format!("got {}", x?))
    write!(text, " {}", text.len()).unwrap();
    write!(text, "{} {} {}", Counted(&count, 1), count.get(), Counted(&count, 2)).unwrap();
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A format macro evaluates its arguments first, in order, and drops them after it has written.
async fn awaits(text: &mut String) {
async fn one() -> u32 {
const FIRST: Numbered = Numbered(1);
const LOUD: Loud = Loud;
const SECOND: Numbered = Numbered(2);
fn early(x: Option<u32>) -> Option<String> {
fn is_send<T: std::future::Future + Send>(_: T) {}
fn main() {
impl Drop for Counted<'_> {
impl Drop for Loud {
impl Drop for Numbered {
impl fmt::Display for Counted<'_> {
impl fmt::Display for Loud {
impl fmt::Display for Numbered {
struct Counted<'a>(&'a Cell<u32>, u32);
struct Loud;
struct Numbered(u8);
use std::cell::Cell;
use std::fmt::{self, Write};
}
}
}
}
}
}
}
}
}
}
