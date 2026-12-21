





















            *byte = self.bytes[self.at];
            self.at += 1;
        &self.0
        for byte in buffer {
        let count = bytes.len().min(2).min(self.room - self.bytes.len());
        let count = self.fill_buf()?.read(buffer)?;
        let end = self.bytes.len().min(self.at + 1);
        Ok(&self.bytes[self.at..end])
        Ok(())
        Ok(())
        Ok(0)
        Ok(0)
        Ok(count)
        Ok(self.at as u64)
        self.at += count;
        self.at = 0;
        self.bytes.write(&bytes[..count])
        self.consume(count);
        }
    at: usize,
    bytes: Vec<u8>,
    bytes: Vec<u8>,
    fn as_ref(&self) -> &[u8] {
    fn consume(&mut self, count: usize) {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
    fn flush(&mut self) -> io::Result<()> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
    fn read_exact(&mut self, buffer: &mut [u8]) -> io::Result<()> {
    fn seek(&mut self, _position: SeekFrom) -> io::Result<u64> {
    fn skip_until(&mut self, _delimiter: u8) -> io::Result<usize> {
    fn stream_position(&mut self) -> io::Result<u64> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
    greet(&mut out)?;
    io::copy(reader, writer)
    let (mut text, mut invalid) = (String::new(), Cursor::new([0xff]));
    let mut line = String::new();
    let mut lines = LineWriter::new(Narrow { bytes: Vec::new(), room: 9 });
    let mut out = Vec::new();
    let mut reader = BufReader::with_capacity(4, Cursor::new(Viewed(b"abcdef".to_vec())));
    let mut slow = Slow { bytes: b"ab\ncd".to_vec(), at: 0 };
    let mut three = [0; 3];
    let mut writer = BufWriter::with_capacity(8, Narrow { bytes: Vec::new(), room: 3 });
    let position = reader.stream_position();
    lines.write_all(b"ab")?;
    lines.write_all(b"c\nd")?;
    Ok(())
    println!("{:?} {:?} {:?}", writer.flush().is_err(), writer.buffer(), writer.get_ref().bytes);
    println!("{:?}", lines.get_ref().bytes);
    println!("{:?}", relay(&mut slow, &mut out));
    println!("{out:?}");
    println!("{three:?} {:?} {position:?}", reader.buffer());
    println!("{} {}", invalid.read_to_string(&mut text).is_err(), invalid.position());
    reader.read_exact(&mut three)?;
    reader.read_line(&mut line)?;
    reader.rewind()?;
    reader.seek_relative(-1)?;
    room: usize,
    writeln!(writer, "hi")
    writer.write_all(b"abcde")?;
    writer.write_all(line.as_bytes())?;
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Impls of the streams' traits, and code that is generic in them, need no proofs.
/// It gives one byte at a time.
/// It takes two bytes at a time, and refuses more once it has `room`.
fn greet(writer: &mut dyn Write) -> io::Result<()> {
fn main() -> io::Result<()> {
fn relay<R: BufRead + Seek, W: Write>(reader: &mut R, writer: &mut W) -> io::Result<u64> {
impl AsRef<[u8]> for Viewed {
impl BufRead for Slow {
impl Read for Slow {
impl Seek for Slow {
impl Write for Narrow {
struct Narrow {
struct Slow {
struct Viewed(Vec<u8>);
use std::io::{self, BufRead, BufReader, BufWriter, Cursor, LineWriter, Read, Seek, SeekFrom, Write};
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
