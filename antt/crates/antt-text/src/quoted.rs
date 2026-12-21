// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A quoted text, `"…"`: how one is read and how one is written. One pair of
//! functions for the surface lexer, `antt fmt`, the printer and the native extensions whose literals
//! are written so.
//!
//! **Read.** Between the quotes stands any character but `"`, `\` and the newline, or an escape. The
//! escapes are Rust's for a string literal: `\\ \" \' \n \r \t \0`, `\xHH` up to `7F`, and `\u{…}` of one to
//! six hexadecimal digits that name a Unicode scalar value. Two departures from Rust: a text ends on its line
//! (no raw newline, no `\` at a line's end), and there is no raw form.
//!
//! **Written.** One spelling for one text, by a closed rule that does not move with the Rust toolchain:
//! a character stands raw, but for `\\`, `\"`, the four short escapes `\n \r \t \0`, and the characters that antt
//! allows in no text ([`escaped`]), which are written `\u{…}` in lower case with no leading zero.

use crate::lexer::invisible;

/// Why a quoted text cannot be read, and at which byte of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fault {
    pub at: usize,
    pub why: String,
}

/// The quoted text that `src` begins with: how many bytes it takes, both quotes counted, and the text that it
/// spells.
///
/// # Panics
/// If `src` does not begin with a quote.
pub fn scan(src: &str) -> Result<(usize, String), Fault> {
    assert!(src.starts_with('"'), "a quoted text begins with a quote");
    let (mut text, mut at) = (String::new(), 1);
    while let Some(c) = src[at..].chars().next() {
        match c {
            '"' => return Ok((at + 1, text)),
            '\n' => break,
            '\\' if src.len() == at + 1 => break,
            '\\' => {
                let (c, len) = escape(&src[at + 1..]).map_err(|why| Fault {
                    at,
                    why: why.to_string(),
                })?;
                text.push(c);
                at += 1 + len;
            }
            _ => {
                text.push(c);
                at += c.len_utf8();
            }
        }
    }
    Err(Fault {
        at: 0,
        why: r"this text has no closing quote on its line; a text ends on its line: write `\n` for a newline in it".to_string(),
    })
}

/// The character that the escape spells whose backslash `after` follows, and how many bytes of `after` it takes.
fn escape(after: &str) -> Result<(char, usize), &'static str> {
    let hex = |digits: &str| {
        let all = digits.bytes().all(|b| b.is_ascii_hexdigit());
        u32::from_str_radix(digits, 16).ok().filter(|_| all)
    };
    match after.chars().next() {
        Some('x') => (after.get(1..3).and_then(hex).filter(|&n| n < 0x80))
            .and_then(char::from_u32)
            .map(|c| (c, 3))
            .ok_or(r"`\x` takes two hexadecimal digits, up to 7F; write a later character itself, or as `\u{…}`"),
        Some('u') => {
            let digits = after[1..].strip_prefix('{').and_then(|b| b.split_once('}'));
            let digits = digits.map(|(d, _)| d).filter(|d| (1..=6).contains(&d.len()));
            let n = digits.and_then(hex).ok_or(
                r"`\u` takes one to six hexadecimal digits in braces, as in `\u{3bb}`",
            )?;
            let c = char::from_u32(n)
                .ok_or("this is no Unicode scalar value: those are 0 to D7FF and E000 to 10FFFF")?;
            Ok((c, digits.map_or(0, str::len) + 3))
        }
        Some(c @ ('\\' | '"' | '\'')) => Ok((c, 1)),
        Some('n') => Ok(('\n', 1)),
        Some('r') => Ok(('\r', 1)),
        Some('t') => Ok(('\t', 1)),
        Some('0') => Ok(('\0', 1)),
        _ => Err(r#"no such escape; the escapes are `\\ \" \' \n \r \t \0 \xHH \u{…}`"#),
    }
}

/// By characters alone: how many bytes the quoted text takes that `src` begins with, both quotes counted. It runs
/// from its `"` to the next `"` on the line that no backslash takes along. `None`: `src` begins with no `"`, or the
/// line ends first. No escape is judged: a backslash takes the next character along, whatever that is, but for a
/// newline. Where [`scan`] reads a text, this is its length. It serves the surface lexer's rule of what is a
/// comment, which passes over quoted texts without reading them.
pub fn extent(src: &str) -> Option<usize> {
    // (bytes: in UTF-8 an ASCII character's byte stands for nothing else)
    let text = src.as_bytes();
    if text.first() != Some(&b'"') {
        return None;
    }
    let mut at = 1;
    loop {
        match *text.get(at)? {
            b'\n' => return None,
            b'"' => return Some(at + 1),
            b'\\' if text.get(at + 1) != Some(&b'\n') => at += 2,
            _ => at += 1,
        }
    }
}

/// The byte literal that `src` begins with, as Rust writes one, `b'a'`: how many bytes it takes, and its number. Between the quotes stands one ASCII character that can be seen, or a
/// space, but not `'` or `\`; or an escape, `\xHH` up to FF.
pub fn byte(src: &str) -> Option<(usize, u8)> {
    let (n, len) = match src.strip_prefix("b'")?.as_bytes() {
        [b'\\', b'x', hex @ ..] => {
            let digits = std::str::from_utf8(hex.get(..2)?).ok()?;
            let all = digits.bytes().all(|b| b.is_ascii_hexdigit());
            (u8::from_str_radix(digits, 16).ok().filter(|_| all)?, 4)
        }
        [b'\\', b'u', ..] | [b'\'', ..] => return None,
        [b'\\', ..] => (escape(&src[3..]).ok()?.0 as u8, 2),
        [c @ b' '..=b'~', ..] => (*c, 1),
        _ => return None,
    };
    (src.as_bytes().get(2 + len) == Some(&b'\'')).then_some((3 + len, n))
}

/// The text that `written` spells, if it is one quoted text and nothing more.
pub fn read(written: &str) -> Option<String> {
    if !written.starts_with('"') {
        return None;
    }
    scan(written)
        .ok()
        .filter(|&(len, _)| len == written.len())
        .map(|(_, text)| text)
}

