// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A format macro evaluates its arguments first, in order, and drops them after it has written.

use std::cell::Cell;
use std::fmt::{self, Write};

struct Counted<'a>(&'a Cell<u32>, u32);

impl fmt::Display for Counted<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.set(self.0.get() + 1);
        write!(f, "shown {}", self.0.get())
    }
}

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        println!("drop {}", self.1);
    }
}

struct Loud;

impl fmt::Display for Loud {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("loud")
    }
}

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop loud");
    }
}

const LOUD: Loud = Loud;

struct Numbered(u8);

impl fmt::Display for Numbered {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl Drop for Numbered {
