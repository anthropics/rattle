// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each kind of stream reads into a list of buffers, and writes from one.

use std::collections::VecDeque;
use std::fs::File;
use std::io::{self, BufReader, BufWriter, Cursor, IoSlice, IoSliceMut, LineWriter, Read, Write};
use std::os::fd::OwnedFd;

/// It inherits both methods.
struct Plain(VecDeque<u8>);

impl Read for Plain {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        self.0.read(buffer)
    }
}

impl Write for Plain {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Only its second write fails.
struct Flaky {
    calls: u32,
}

impl Write for Flaky {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.calls += 1;
        if self.calls == 2 {
            return Err(io::ErrorKind::ConnectionReset.into());
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn pieces() -> [IoSlice<'static>; 4] {
    [
        IoSlice::new(b""),
        IoSlice::new(b"ab"),
        IoSlice::new(b""),
        IoSlice::new(b"cd\n"),
    ]
}

fn gather<W: Write>(name: &str, mut writer: W) -> W {
    let count = writer.write_vectored(&pieces()).unwrap();
    println!("{name} took {count}");
    writer
}

fn scatter<R: Read>(name: &str, mut reader: R) {
    let (mut one, mut other) = ([0; 2], [0; 2]);
    let mut buffers = [
        IoSliceMut::new(&mut []),
        IoSliceMut::new(&mut one),
        IoSliceMut::new(&mut other),
    ];
    let count = reader.read_vectored(&mut buffers).unwrap();
    println!("{name} gave {count}: {buffers:?}");
}

fn writers() {
    println!("{:?}", gather("a default", Plain(VecDeque::new())).0);
    println!("{:?}", gather("a vector", Vec::new()));
    println!("{:?}", gather("a queue", VecDeque::new()));
    println!("{:?}", gather("a cursor", Cursor::new([0; 3])).into_inner());
    println!("{:?}", gather("a growing cursor", Cursor::new(vec![9])).into_inner());
