


















        Journal { file, lines: 0 }
        Ok(Journal::new(File::create(path)?))
        self.file
        self.file.flush()
        self.file.write(bytes)
        self.file.write_all(line)
        self.lines += 1;
        Sink::Nowhere => 0,
        Sink::One(_) => 1,
        Sink::Several(files) => files.len(),
    assert!(count(&one) + count(&several) + count_none() == 2);
    assert!(one.tag == 7 && chain.file.is_none() && chain.next.is_some());
    count(&Tagged { tag: (), sink: Sink::Nowhere })
    file: File,
    file: Option<File>,
    fn add(&mut self, line: &[u8]) -> io::Result<()> {
    fn create(path: &str) -> io::Result<Journal> {
    fn flush(&mut self) -> io::Result<()> {
    fn into_file(self) -> File {
    fn new(file: File) -> Journal {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
    journal.add(b"one\n")?;
    journal.write_all(b"hi\n")?;
    let chain = Chain { file: None, next: Some(Box::new(last)) };
    let files = vec![greet(File::create("second")?)?];
    let last = Chain { file: Some(File::open("first")?), next: None };
    let mut journal = Journal::create("first")?;
    let mut journal = Journal::new(file);
    let one = Tagged { tag: 7u8, sink: Sink::One(journal) };
    let several = Tagged { tag: true, sink: Sink::Several(files) };
    lines: u8,
    match &tagged.sink {
    next: Option<Box<Chain>>,
    Nowhere,
    Ok(())
    Ok(journal.into_file())
    One(Journal),
    Several(Vec<File>),
    sink: Sink,
    tag: T,
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Types that hold a file, with no `impl Owns`.
/// Its header has only the file, and its body only the type that holds one.
/// Nothing here names a file.
enum Sink {
fn count<T>(tagged: &Tagged<T>) -> usize {
fn count_none() -> usize {
fn greet(file: File) -> io::Result<File> {
fn main() -> io::Result<()> {
impl Journal {
impl Write for Journal {
struct Chain {
struct Journal {
struct Tagged<T> {
use std::fs::File;
use std::io::{self, Write};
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
