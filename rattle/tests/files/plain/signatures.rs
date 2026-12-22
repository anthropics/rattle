


















            file: self.opener.open()?,
        &mut self.file
        1
        File::create(self.0)
        Ok(Journal {
        opener: Box::new(Path("journal")),
        self.file().write_all(b"note")
        work(self.file())
        })
    file: File,
    fn count(&self) -> u8 {
    fn count(&self) -> u8;
    fn file(&mut self) -> &mut File {
    fn file(&mut self) -> &mut File;
    fn journal(&self) -> io::Result<Journal> {
    fn note(&mut self) -> io::Result<()> {
    fn open(&self) -> io::Result<File> {
    fn open(&self) -> io::Result<File>;
    fn with<R>(&mut self, work: impl FnOnce(&mut File) -> R) -> R {
    it.count() > 0 && it.open().is_ok()
    journal.note()?;
    let _ = run();
    let empty: Box<dyn Fn(&File) -> bool> = Box::new(|file| file.set_len(0).is_ok());
    let mut journal = store.journal()?;
    let store = Store {
    Ok(journal.with(|file| empty(file)) && can_open(&Path("third")))
    opener.open()
    opener: Box<dyn Opens>,
    writer(&Path("other"))?.write_all(b"line")?;
    }
    }
    }
    }
    }
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A file in a trait's methods, in a `dyn Fn`, and behind a returned `impl Trait`.
/// It mentions `File` only through its supertrait.
/// No field is a file.
fn can_open<T: Counted>(it: &T) -> bool {
fn main() {
fn run() -> io::Result<bool> {
fn writer(opener: &dyn Opens) -> io::Result<impl Write + use<>> {
impl Counted for Path {
impl Opens for Path {
impl Sink for Journal {
impl Store {
struct Journal {
struct Path(&'static str);
struct Store {
trait Counted: Opens {
trait Opens {
trait Sink {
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
}
}
}
