// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A file in a trait's methods, in a `dyn Fn`, and behind a returned `impl Trait`.

use std::fs::File;
use std::io::{self, Write};

trait Opens {
    fn open(&self) -> io::Result<File>;
}

/// It mentions `File` only through its supertrait.
trait Counted: Opens {
    fn count(&self) -> u8;
}

struct Path(&'static str);

impl Opens for Path {
    fn open(&self) -> io::Result<File> {
        File::create(self.0)
    }
}

impl Counted for Path {
    fn count(&self) -> u8 {
        1
    }
}

trait Sink {
    fn file(&mut self) -> &mut File;

    fn note(&mut self) -> io::Result<()> {
        self.file().write_all(b"note")
    }

    fn with<R>(&mut self, work: impl FnOnce(&mut File) -> R) -> R {
        work(self.file())
    }
}

struct Journal {
    file: File,
