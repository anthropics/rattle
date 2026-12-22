












                    "`{c}` stands for itself in a quoted name: only a character that cannot is escaped, so that a name has one spelling"
                ),
                format!(
                format!("in a quoted name this character is written `\\u{{{code:x}}}`"),
                here,
                here,
            (here, format!("{why}: in a quoted name {how}"))
            ));
            ));
            .and_then(char::from_u32)
            .and_then(|r| r.split_once('}'))
            .map(|(digits, _)| digits)
            .ok_or_else(|| wrong("this backslash begins no escape"))?;
            .ok_or_else(|| wrong("this escape is the code of no character"))?;
            let c = rest[at..].chars().next().expect("found there");
            let code = u32::from(c);
            let how = "an escape is `\\u{H}`, H the character's code in lower-case hexadecimal digits, one to six, with no leading zero";
            return Err((
            return Err((
            return Err(wrong("this backslash begins no escape"));
            return Err(wrong("this escape has a leading zero"));
        && !name.bytes().all(|b| b.is_ascii_digit())
        && !name.ends_with('-')
        && !name.starts_with('-')
        && keyword(name).is_none()
        && name.chars().all(is_ident_char)
        // `--` starts a comment, and so does `{-a`; `b-}` ends one
        // a number reads as a level or a dimension
        false => c.to_string(),
        false => Cow::Owned(format!("\"{}\"", pieces(name))),
        false => pieces(name),
        false => text_name(name),
        if !is_escaped(c) {
        if !rest[at..].starts_with('\\') {
        if digits.is_empty() || digits.len() > 6 || !digits.bytes().all(plain) {
        if digits.len() > 1 && digits.starts_with('0') {
        let c = (u32::from_str_radix(digits, 16).ok())
        let digits = (rest[at..].strip_prefix("\\u{"))
        let here = pieces.len() - rest.len() + at;
        let plain = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
        let wrong = |why: &str| {
        name.push(c);
        name.push_str(&rest[..at]);
        rest = &rest[at + "\\u{}".len() + digits.len()..];
        return Cow::Borrowed(text);
        return Ok(Cow::Borrowed(pieces));
        true => Cow::Borrowed("\"\""),
        true => Cow::Borrowed(name),
        true => Cow::Borrowed(name),
        true => format!("\\u{{{:x}}}", u32::from(c)),
        }
        }
        }
        }
        };
    !name.is_empty()
    (printer.writing_names(text_name).writing_labels(text_label)).marking_literals()
    c == '"' || c == '\\' || c == '\n' || is_forbidden(c)
    Cow::Owned(text.chars().map(piece).collect())
    escaping(message, |c| c == '\n' || is_forbidden(c))
    escaping(name, is_escaped)
    if !pieces.contains(is_escaped) {
    if !text.contains(escaped) {
    let digits = !name.is_empty() && name.len() <= 9 && name.bytes().all(|b| b.is_ascii_digit());
    let mut name = String::with_capacity(pieces.len());
    let mut rest = pieces;
    let piece = |c: char| match escaped(c) {
    match digits && (name == "0" || !name.starts_with('0')) {
    match is_text_name(name) {
    match name.is_empty() {
    name.push_str(rest);
    Ok(Cow::Owned(name))
    while let Some(at) = rest.find(is_escaped) {
    }
    }
    }
    }
    }
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! cannot stand for itself between double quotes is written `\u{H}`, its code in hexadecimal.
//! How a name is spelled in core text and in listings (docs/listing.md, "Names").
//! The kernel takes any string for a name. A text holds only what a reader sees, so a character that
/// `name` as the printers of core text and of listings write it: itself if it is a plain identifier,
/// `printer`, writing names as core text spells them and marking native literals ([`Printer::marking_literals`]): for text meant to be loaded
/// `text` with `\u{H}` for each of its characters that `escaped` picks.
/// A field's name in `{f : A}`, `record {f = t}` and `t.f`: like [`text_name`], except that a number stands
/// A message that may state names as they are, made fit for one line of a report: an escape for each
/// A name as a comment line or a line of a report states it: its pieces, without the quotes, so that it
/// A name's pieces: what stands between the quotes of its quoted spelling. Two names never have the same.
/// again, which is what this crate prints of a session, `antt nf` and `antt type` on a core file included.
/// and every character that no text may hold.
/// bare there (a positional field's name) if it is spelled as one writes a number. A reader may keep a
/// cannot end the line. The empty name alone keeps them. (No pieces hold a raw double quote.)
/// character that no line may hold. The double quote and the backslash stay, since the prose around a name
/// else its quoted spelling, `"Core.Path.refl"`, `"◌×'◌"`, `"a\u{22}b"`, `""`.
/// it: one plain identifier, by the lexer's own tables. (A field's name: [`text_label`].)
/// may hold them and neither ends a line.
/// number by its value, in 32 bits: `01` would come back as `1`, and one of ten digits perhaps not at all.
/// offset), and what is wrong with it. A name has one spelling, so an escape that is not needed, or not
/// The name whose pieces are `pieces`. `Err`: where the first thing stands that is no piece (a byte
/// Whether `c` cannot stand for itself in a quoted name: the double quote, the backslash, the line end,
/// Whether `name` reads back as written, wherever a name can stand and whatever stands before and after
/// written in the one way, is an error too.
const _: () = assert!(crate::atoms::HOLE == crate::print::HOLE);
fn escaping(text: &str, escaped: fn(char) -> bool) -> Cow<'_, str> {
pub fn is_escaped(c: char) -> bool {
pub fn is_text_name(name: &str) -> bool {
pub fn of_pieces(pieces: &str) -> Result<Cow<'_, str>, (usize, String)> {
pub fn one_line(message: &str) -> Cow<'_, str> {
pub fn pieces(name: &str) -> Cow<'_, str> {
pub fn quoting(printer: Printer<'_>) -> Printer<'_> {
pub fn stated(name: &str) -> Cow<'_, str> {
pub fn text_label(name: &str) -> Cow<'_, str> {
pub fn text_name(name: &str) -> Cow<'_, str> {
pub use antt_bytes::made::*;
use crate::lexer::{is_forbidden, is_ident_char, keyword};
use crate::print::Printer;
use std::borrow::Cow;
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
