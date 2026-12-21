// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls of the streams' traits, and code that is generic in them, need no proofs.

use std::io::{self, BufRead, BufReader, BufWriter, Cursor, LineWriter, Read, Seek, SeekFrom, Write};

/// It gives one byte at a time.
struct Slow {
    bytes: Vec<u8>,
    at: usize,
}

impl Read for Slow {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        let count = self.fill_buf()?.read(buffer)?;
        self.consume(count);
        Ok(count)
    }

    fn read_exact(&mut self, buffer: &mut [u8]) -> io::Result<()> {
        for byte in buffer {
            *byte = self.bytes[self.at];
            self.at += 1;
        }
        Ok(())
    }
}

impl BufRead for Slow {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        let end = self.bytes.len().min(self.at + 1);
        Ok(&self.bytes[self.at..end])
    }

    fn consume(&mut self, count: usize) {
        self.at += count;
    }

    fn skip_until(&mut self, _delimiter: u8) -> io::Result<usize> {
        Ok(0)
    }
}

impl Seek for Slow {
    fn seek(&mut self, _position: SeekFrom) -> io::Result<u64> {
        self.at = 0;
        Ok(0)
    }

    fn stream_position(&mut self) -> io::Result<u64> {
        Ok(self.at as u64)
    }
}

/// It takes two bytes at a time, and refuses more once it has `room`.
struct Narrow {
    bytes: Vec<u8>,
    room: usize,
}
