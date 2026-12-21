















                    at,
                    why: why.to_string(),
                !w.chars().any(crate::lexer::is_forbidden) && !w.contains('\n'),
                "{w}"
                .ok_or("this is no Unicode scalar value: those are 0 to D7FF and E000 to 10FFFF")?;
                at += 1 + len;
                at += c.len_utf8();
                let (c, len) = escape(&src[at + 1..]).map_err(|why| Fault {
                r"`\u` takes one to six hexadecimal digits in braces, as in `\u{3bb}`",
                text.push(c);
                text.push(c);
                })?;
            "",
            "--",
            "---",
            "-{-",
            "\"\"",
            "\\n",
            "a b",
            "a--b",
            "a\u{301}",
            "{-",
            "{--}",
            "λ → ∷",
            '"' => out.push_str("\\\""),
            '"' => return Ok((at + 1, text)),
            '\0' => out.push_str("\\0"),
            '\\' => out.push_str("\\\\"),
            '\\' => {
            '\\' if src.len() == at + 1 => break,
            '\n' => break,
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            ("", None),
            ("\"", None),
            ("\"abc", 0, "no closing quote"),
            ("\"abc", None),
            ("\"abc\\", 0, "no closing quote"),
            ("\"abc\\", None),
            ("\"abc\\\ndef\"", 4, "no such escape"),
            ("\"abc\\\ndef\"", None),
            ("\"abc\ndef\"", 0, "no closing quote"),
            ("\"abc\ndef\"", None),
            ("a\"b\"", None),
            (r#""""#, Some(2)),
            (r#""\'""#, r#""'""#),
            (r#""\q" c"#, Some(4)),
            (r#""\u41""#, 1, "in braces"),
            (r#""\u{110000}""#, 1, "no Unicode scalar value"),
            (r#""\u{1234567}""#, 1, "one to six"),
            (r#""\u{1_0}""#, 1, "one to six"),
            (r#""\u{200B}\u{7f}""#, r#""\u{200b}\u{7f}""#),
            (r#""\u{a}\x09\u{0}""#, r#""\n\t\0""#),
            (r#""\u{d800}""#, 1, "no Unicode scalar value"),
            (r#""\u{dfff}""#, 1, "no Unicode scalar value"),
            (r#""\u{}""#, 1, "one to six"),
            (r#""\x4""#, 1, "two hexadecimal digits"),
            (r#""\x41\u{42}\u{0043}""#, r#""ABC""#),
            (r#""\x80""#, 1, "up to 7F"),
            (r#""a -- b" c"#, Some(8)),
            (r#""a -\u{2d} b""#, r#""a -- b""#),
            (r#""a\"b" c"#, Some(6)),
            (r#""a\\" c""#, Some(5)),
            (r#""a\q""#, 2, "no such escape"),
            (r#""{\u{2d}""#, r#""{-""#),
            (r#""λ" c"#, Some(4)),
            (u8::from_str_radix(digits, 16).ok().filter(|_| all)?, 4)
            );
            )?;
            .and_then(char::from_u32)
            .map(|c| (c, 3))
            .ok_or(r"`\x` takes two hexadecimal digits, up to 7F; write a later character itself, or as `\u{…}`"),
            _ => at += 1,
            _ => out.push(c),
            _ => {
            _ if escaped(c) => out.push_str(&format!("\\u{{{:x}}}", u32::from(c))),
            assert!(
            assert!(fault.why.contains(words), "{written}: {}", fault.why);
            assert_eq!(escaped(c), forbidden, "U+{:04X}", u32::from(c));
            assert_eq!(extent(&w), Some(w.len()), "{w}");
            assert_eq!(extent(src), len, "{src:?}");
            assert_eq!(fault.at, at, "{written}");
            assert_eq!(read(&w).as_ref(), Some(t), "{w}");
            assert_eq!(write(&read(written).expect(written)), canonical);
            b'"' => return Some(at + 1),
            b'\\' if text.get(at + 1) != Some(&b'\n') => at += 2,
            b'\n' => return None,
            let all = digits.bytes().all(|b| b.is_ascii_hexdigit());
            let c = char::from_u32(n)
            let digits = after[1..].strip_prefix('{').and_then(|b| b.split_once('}'));
            let digits = digits.map(|(d, _)| d).filter(|d| (1..=6).contains(&d.len()));
            let digits = std::str::from_utf8(hex.get(..2)?).ok()?;
            let fault = scan(written).expect_err(written);
            let forbidden = crate::lexer::is_forbidden(c) || c == '\n';
            let n = digits.and_then(hex).ok_or(
            let w = write(t);
            Ok((c, digits.map_or(0, str::len) + 3))
            texts.push(t.to_string());
            }
            }
        '\0'..='\u{1f}' | '\u{7f}'..='\u{a0}' | '\u{1680}' | '\u{2000}'..='\u{200a}'
        .filter(|&(len, _)| len == written.len())
        .map(|(_, text)| text)
        .ok()
        // what follows the closing quote is not the text's
        [b'\\', ..] => (escape(&src[3..]).ok()?.0 as u8, 2),
        [b'\\', b'u', ..] | [b'\'', ..] => return None,
        [b'\\', b'x', hex @ ..] => {
        [c @ b' '..=b'~', ..] => (*c, 1),
        ] {
        ] {
        ] {
        ] {
        _ => Err(r#"no such escape; the escapes are `\\ \" \' \n \r \t \0 \xHH \u{…}`"#),
        _ => return None,
        assert_eq!(read("ab"), None);
        assert_eq!(read(r#""ab" c"#), None);
        assert_eq!(scan(r#""ab" c"#), Ok((4, "ab".to_string())));
        at: 0,
        for (src, len) in [
        for (written, at, words) in [
        for (written, canonical) in [
        for c in (0..=0x10FFFF).filter_map(char::from_u32) {
        for t in &texts {
        for t in [
        let all = digits.bytes().all(|b| b.is_ascii_hexdigit());
        let every = (0..=0x10FFFF).filter_map(char::from_u32);
        let mut texts: Vec<String> = every.map(String::from).collect();
        match *text.get(at)? {
        match c {
        match c {
        return None;
        return None;
        Some('0') => Ok(('\0', 1)),
        Some('n') => Ok(('\n', 1)),
        Some('r') => Ok(('\r', 1)),
        Some('t') => Ok(('\t', 1)),
        Some('u') => {
        Some('x') => (after.get(1..3).and_then(hex).filter(|&n| n < 0x80))
        Some(c @ ('\\' | '"' | '\'')) => Ok((c, 1)),
        u32::from_str_radix(digits, 16).ok().filter(|_| all)
        why: r"this text has no closing quote on its line; a text ends on its line: write `\n` for a newline in it".to_string(),
        | '\u{2028}' | '\u{2029}' | '\u{202f}' | '\u{205f}' | '\u{3000}')
        || invisible(c).is_some()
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
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (src.as_bytes().get(2 + len) == Some(&b'\'')).then_some((3 + len, n))
    // (bytes: in UTF-8 an ASCII character's byte stands for nothing else)
    /// What [`extent`] takes for a text, by characters alone, and what it does not.
    assert!(src.starts_with('"'), "a quoted text begins with a quote");
    Err(Fault {
    fn a_written_text_is_read_back_and_holds_nothing_that_no_text_may_hold() {
    fn how_far_a_text_goes_by_characters_alone() {
    fn one_spelling() {
    fn what_is_escaped_is_what_no_text_may_hold() {
    fn what_is_refused() {
    for c in text.chars() {
    if !written.starts_with('"') {
    if text.first() != Some(&b'"') {
    let (mut text, mut at) = (String::new(), 1);
    let (n, len) = match src.strip_prefix("b'")?.as_bytes() {
    let hex = |digits: &str| {
    let mut at = 1;
    let mut out = String::with_capacity(text.len() + 2);
    let text = src.as_bytes();
    loop {
    match after.chars().next() {
    matches!(c,
    out
    out.push('"');
    out.push('"');
    pub at: usize,
    pub why: String,
    scan(written)
    use super::*;
    while let Some(c) = src[at..].chars().next() {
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
    })
    };
    };
#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! (no raw newline, no `\` at a line's end), and there is no raw form.
//! **Read.** Between the quotes stands any character but `"`, `\` and the newline, or an escape. The
//! **Written.** One spelling for one text, by a closed rule that does not move with the Rust toolchain:
//! a character stands raw, but for `\\`, `\"`, the four short escapes `\n \r \t \0`, and the characters that antt
//! A quoted text, `"…"`: how one is read and how one is written. One pair of
//! allows in no text ([`escaped`]), which are written `\u{…}` in lower case with no leading zero.
//! are written so.
//! escapes are Rust's for a string literal: `\\ \" \' \n \r \t \0`, `\xHH` up to `7F`, and `\u{…}` of one to
//! functions for the surface lexer, `antt fmt`, the printer and the native extensions whose literals
//! six hexadecimal digits that name a Unicode scalar value. Two departures from Rust: a text ends on its line
///
/// # Panics
/// `text` as it is written, quotes and all. [`read`] gives it back.
/// By characters alone: how many bytes the quoted text takes that `src` begins with, both quotes counted. It runs
/// comment, which passes over quoted texts without reading them.
/// from its `"` to the next `"` on the line that no backslash takes along. `None`: `src` begins with no `"`, or the
/// If `src` does not begin with a quote.
/// line ends first. No escape is judged: a backslash takes the next character along, whatever that is, but for a
/// newline. The control characters and the white space are written out here, where that function asks
/// newline. Where [`scan`] reads a text, this is its length. It serves the surface lexer's rule of what is a
/// Rust's tables, so that how a text is written cannot move with the toolchain; a test holds the two together.
/// space, but not `'` or `\`; or an escape, `\xHH` up to FF.
/// spells.
/// The byte literal that `src` begins with, as Rust writes one, `b'a'`: how many bytes it takes, and its number. Between the quotes stands one ASCII character that can be seen, or a
/// The character that the escape spells whose backslash `after` follows, and how many bytes of `after` it takes.
/// The quoted text that `src` begins with: how many bytes it takes, both quotes counted, and the text that it
/// The text that `written` spells, if it is one quoted text and nothing more.
/// Whether `c` is one of the characters that antt allows in no text ([`crate::lexer::is_forbidden`]) or the
/// Why a quoted text cannot be read, and at which byte of it.
fn escape(after: &str) -> Result<(char, usize), &'static str> {
fn escaped(c: char) -> bool {
mod tests {
pub fn byte(src: &str) -> Option<(usize, u8)> {
pub fn extent(src: &str) -> Option<usize> {
pub fn read(written: &str) -> Option<String> {
pub fn scan(src: &str) -> Result<(usize, String), Fault> {
pub fn write(text: &str) -> String {
pub struct Fault {
use crate::lexer::invisible;
}
}
}
}
}
}
}
}
}
