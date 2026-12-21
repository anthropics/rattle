// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types that hold a file, with no `impl Owns`.

use std::fs::File;
use std::io::{self, Write};

struct Journal {
    file: File,
    lines: u8,
}

impl Journal {
    fn new(file: File) -> Journal {
        Journal { file, lines: 0 }
    }

    fn create(path: &str) -> io::Result<Journal> {
        Ok(Journal::new(File::create(path)?))
    }

    fn add(&mut self, line: &[u8]) -> io::Result<()> {
        self.lines += 1;
        self.file.write_all(line)
    }

    fn into_file(self) -> File {
        self.file
    }
}

impl Write for Journal {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.file.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.file.flush()
    }
}

enum Sink {
    Nowhere,
    One(Journal),
    Several(Vec<File>),
}
