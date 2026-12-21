// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Byte offsets ↔ the protocol's positions (zero-based line, UTF-16 code-unit column).

use serde_json::{Value, json};

/// Line starts of one text, for converting both ways.
pub struct LineIndex<'a> {
    text: &'a str,
    /// Byte offset of the first character of each line (line 0 starts at 0).
    starts: Vec<usize>,
}

impl<'a> LineIndex<'a> {
    pub fn new(text: &'a str) -> LineIndex<'a> {
        let mut starts = vec![0];
        for (i, b) in text.bytes().enumerate() {
            if b == b'\n' {
                starts.push(i + 1);
            }
        }
        LineIndex { text, starts }
    }

    /// The line a byte offset is on (clamped into the text).
    pub fn line_of(&self, offset: usize) -> usize {
        let offset = offset.min(self.text.len());
        match self.starts.binary_search(&offset) {
            Ok(l) => l,
            Err(l) => l - 1,
        }
    }

    /// (line, UTF-16 column) of a byte offset (clamped into the text; an offset inside a
    /// multi-byte character counts as that character's start).
    pub fn position(&self, offset: usize) -> (u32, u32) {
        let mut offset = offset.min(self.text.len());
        while !self.text.is_char_boundary(offset) {
            offset -= 1;
        }
        let line = self.line_of(offset);
        let col: usize = self.text[self.starts[line]..offset]
            .chars()
            .map(char::len_utf16)
