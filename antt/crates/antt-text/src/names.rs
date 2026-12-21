// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a name is spelled in core text and in listings (docs/listing.md, "Names").
//!
//! The kernel takes any string for a name. A text holds only what a reader sees, so a character that
//! cannot stand for itself between double quotes is written `\u{H}`, its code in hexadecimal.

use crate::lexer::{is_forbidden, is_ident_char, keyword};
use crate::print::Printer;
pub use antt_bytes::made::*;
use std::borrow::Cow;

const _: () = assert!(crate::atoms::HOLE == crate::print::HOLE);

/// Whether `name` reads back as written, wherever a name can stand and whatever stands before and after
/// it: one plain identifier, by the lexer's own tables. (A field's name: [`text_label`].)
pub fn is_text_name(name: &str) -> bool {
    !name.is_empty()
        && name.chars().all(is_ident_char)
        && keyword(name).is_none()
        // `--` starts a comment, and so does `{-a`; `b-}` ends one
        && !name.starts_with('-')
        && !name.ends_with('-')
        // a number reads as a level or a dimension
        && !name.bytes().all(|b| b.is_ascii_digit())
}

/// `name` as the printers of core text and of listings write it: itself if it is a plain identifier,
/// else its quoted spelling, `"Core.Path.refl"`, `"◌×'◌"`, `"a\u{22}b"`, `""`.
pub fn text_name(name: &str) -> Cow<'_, str> {
    match is_text_name(name) {
        true => Cow::Borrowed(name),
        false => Cow::Owned(format!("\"{}\"", pieces(name))),
    }
}

/// A field's name in `{f : A}`, `record {f = t}` and `t.f`: like [`text_name`], except that a number stands
/// bare there (a positional field's name) if it is spelled as one writes a number. A reader may keep a
/// number by its value, in 32 bits: `01` would come back as `1`, and one of ten digits perhaps not at all.
pub fn text_label(name: &str) -> Cow<'_, str> {
    let digits = !name.is_empty() && name.len() <= 9 && name.bytes().all(|b| b.is_ascii_digit());
    match digits && (name == "0" || !name.starts_with('0')) {
        true => Cow::Borrowed(name),
        false => text_name(name),
    }
}

/// `printer`, writing names as core text spells them and marking native literals ([`Printer::marking_literals`]): for text meant to be loaded
/// again, which is what this crate prints of a session, `antt nf` and `antt type` on a core file included.
pub fn quoting(printer: Printer<'_>) -> Printer<'_> {
    (printer.writing_names(text_name).writing_labels(text_label)).marking_literals()
}

/// Whether `c` cannot stand for itself in a quoted name: the double quote, the backslash, the line end,
/// and every character that no text may hold.
pub fn is_escaped(c: char) -> bool {
    c == '"' || c == '\\' || c == '\n' || is_forbidden(c)
}

/// `text` with `\u{H}` for each of its characters that `escaped` picks.
fn escaping(text: &str, escaped: fn(char) -> bool) -> Cow<'_, str> {
    if !text.contains(escaped) {
        return Cow::Borrowed(text);
    }
    let piece = |c: char| match escaped(c) {
        true => format!("\\u{{{:x}}}", u32::from(c)),
        false => c.to_string(),
    };
    Cow::Owned(text.chars().map(piece).collect())
}

/// A name's pieces: what stands between the quotes of its quoted spelling. Two names never have the same.
