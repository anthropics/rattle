





















            return Err(io::ErrorKind::ConnectionReset.into());
        if self.calls == 2 {
        IoSlice::advance_slices(&mut rest, count);
        IoSlice::advance_slices(&mut rest, outcome.unwrap_or(0));
        IoSlice::new(b""),
        IoSlice::new(b""),
        IoSlice::new(b"a\n"),
        IoSlice::new(b"ab"),
        IoSlice::new(b"b\n"),
        IoSlice::new(b"c"),
        IoSlice::new(b"cd\n"),
        IoSliceMut::new(&mut []),
        IoSliceMut::new(&mut one),
        IoSliceMut::new(&mut other),
        let mut list = pieces();
        let mut rest = &mut list[..];
        let outcome = writer.write_vectored(rest);
        let writer = gather("a buffer", BufWriter::with_capacity(capacity, Vec::new()));
        Ok(())
        Ok(())
        Ok(bytes.len())
        println!("{:?} {:?}", writer.get_ref(), writer.buffer());
        println!("{outcome:?}");
        println!("{rest:?}");
        self.0.read(buffer)
        self.0.write(bytes)
        self.calls += 1;
        }
    // This panics.
    [
    ]
    ];
    ];
    advancing();
    calls: u32,
    descriptors();
    fn flush(&mut self) -> io::Result<()> {
    fn flush(&mut self) -> io::Result<()> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
    for capacity in [4, 8] {
    for count in 0..=5 {
    gather("a dyn", Box::new(Vec::new()) as Box<dyn Write>);
    gather("a file", File::from(OwnedFd::from(writer)));
    gather("a pipe", &writer);
    gather("a sink", io::sink());
    gather("a slice", &mut [0; 4][..]);
    gather("standard output", io::stdout());
    IoSlice::advance_slices(&mut &mut pieces()[..], 6);
    IoSliceMut::advance_slices(&mut rest, 3);
    let (mut one, mut other) = ([0; 2], [0; 2]);
    let (mut one, mut other) = ([1, 2], [3, 4, 5]);
    let (reader, writer) = io::pipe().unwrap();
    let bytes: &[u8] = &[1, 2, 3];
    let count = reader.read_vectored(&mut buffers).unwrap();
    let count = writer.write_vectored(&list).unwrap();
    let count = writer.write_vectored(&pieces()).unwrap();
    let mut buffers = [
    let mut list = [
    let mut list = [IoSliceMut::new(&mut one), IoSliceMut::new(&mut other)];
    let mut rest = &mut list[..2];
    let mut rest = &mut list[..];
    let mut writer = LineWriter::new(Flaky { calls: 0 });
    let mut writer = LineWriter::new(Vec::new());
    lines();
    println!("took {count}, and passed on {:?}", writer.get_ref());
    println!("{:?}", gather("a buffer of lines", LineWriter::new(Vec::new())).get_ref());
    println!("{:?}", gather("a cursor", Cursor::new([0; 3])).into_inner());
    println!("{:?}", gather("a default", Plain(VecDeque::new())).0);
    println!("{:?}", gather("a growing cursor", Cursor::new(vec![9])).into_inner());
    println!("{:?}", gather("a queue", VecDeque::new()));
    println!("{:?}", gather("a vector", Vec::new()));
    println!("{name} gave {count}: {buffers:?}");
    println!("{name} took {count}");
    println!("{one:?} {other:?}");
    println!("{}", rest[0].is_empty());
    readers();
    rest[0].advance(2);
    rest[0][0] = 9;
    scatter("a chain", io::empty().chain(bytes));
    scatter("a cursor", Cursor::new([1, 2, 3, 4, 5]));
    scatter("a default", Plain(VecDeque::from([1, 2, 3])));
    scatter("a dyn", &mut Cursor::new(bytes) as &mut dyn Read);
    scatter("a file", File::from(OwnedFd::from(reader)));
    scatter("a large buffer", BufReader::with_capacity(8, bytes));
    scatter("a pipe", &reader);
    scatter("a repeat", io::repeat(7));
    scatter("a slice", bytes);
    scatter("a small buffer", BufReader::with_capacity(2, bytes));
    scatter("nothing", io::empty());
    while !rest.is_empty() {
    writer
    writers();
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Each kind of stream reads into a list of buffers, and writes from one.
/// It inherits both methods.
/// Only its second write fails.
fn advancing() {
fn descriptors() {
fn gather<W: Write>(name: &str, mut writer: W) -> W {
fn lines() {
fn main() {
fn pieces() -> [IoSlice<'static>; 4] {
fn readers() {
fn scatter<R: Read>(name: &str, mut reader: R) {
fn writers() {
impl Read for Plain {
impl Write for Flaky {
impl Write for Plain {
struct Flaky {
struct Plain(VecDeque<u8>);
use std::collections::VecDeque;
use std::fs::File;
use std::io::{self, BufReader, BufWriter, Cursor, IoSlice, IoSliceMut, LineWriter, Read, Write};
use std::os::fd::OwnedFd;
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
