// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Read, Write};

fn read_two(file: &mut File) -> io::Result<usize> {
    let mut two = [0; 2];
    file.read(&mut two)
}

fn main() -> io::Result<()> {
    let mut out = BufWriter::new(File::create("lines")?);
    writeln!(out, "a\nb")?;
    drop(out);
