









                return start + i;
                starts.push(i + 1);
            .chars()
            .map(char::len_utf16)
            .sum();
            end -= 1;
            end -= 1;
            Err(l) => l - 1,
            if b == b'\n' {
            if units >= character || c == '\n' {
            offset -= 1;
            Ok(l) => l,
            return self.text.len();
            units += c.len_utf16() as u32;
            }
            }
        (line as u32, col as u32)
        (start, end)
        end
        for (i, b) in text.bytes().enumerate() {
        for (i, c) in self.text[start..end].char_indices() {
        if end > start && b[end - 1] == b'\n' {
        if end > start && b[end - 1] == b'\r' {
        if line >= self.starts.len() {
        json!({"line": line, "character": character})
        json!({"start": self.position_json(start), "end": self.position_json(end)})
        let (line, character) = self.position(offset);
        let b = self.text.as_bytes();
        let col: usize = self.text[self.starts[line]..offset]
        let end = self.starts.get(line + 1).map_or(self.text.len(), |&e| e);
        let line = line as usize;
        let line = self.line_of(offset);
        let mut end = self.starts.get(line + 1).map_or(self.text.len(), |&e| e);
        let mut offset = offset.min(self.text.len());
        let mut starts = vec![0];
        let mut units = 0u32;
        let offset = offset.min(self.text.len());
        let start = self.starts[line];
        let start = self.starts[line];
        LineIndex { text, starts }
        match self.starts.binary_search(&offset) {
        while !self.text.is_char_boundary(offset) {
        }
        }
        }
        }
        }
        }
        }
    /// (line, UTF-16 column) of a byte offset (clamped into the text; an offset inside a
    /// Byte offset of the first character of each line (line 0 starts at 0).
    /// multi-byte character counts as that character's start).
    /// The byte offset of a protocol position (clamped to the line's end).
    /// The byte range of line `line`, without its newline.
    /// The line a byte offset is on (clamped into the text).
    pub fn line_of(&self, offset: usize) -> usize {
    pub fn line_span(&self, line: usize) -> (usize, usize) {
    pub fn new(text: &'a str) -> LineIndex<'a> {
    pub fn offset(&self, line: u32, character: u32) -> usize {
    pub fn position(&self, offset: usize) -> (u32, u32) {
    pub fn position_json(&self, offset: usize) -> Value {
    pub fn range_json(&self, start: usize, end: usize) -> Value {
    starts: Vec<usize>,
    text: &'a str,
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Byte offsets ↔ the protocol's positions (zero-based line, UTF-16 code-unit column).
/// Line starts of one text, for converting both ways.
impl<'a> LineIndex<'a> {
pub struct LineIndex<'a> {
use serde_json::{Value, json};
}
}
