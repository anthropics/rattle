// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A text that does not parse, made to parse for the editor. What cannot be read is put aside: blanks stand in its place, byte for
//! byte, so every other byte offset stays, and a hole stands there if a term can.

use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::span::Span;
use std::ops::Range;

/// How many parses are tried before all from the first error on is put aside.
const READINGS: usize = 96;

pub(super) struct Mended {
    /// as long as the text that was written
    pub(super) text: String,
    /// why stretches were put aside
    pub(super) errors: Vec<SyntaxError>,
    pub(super) aside: Vec<Aside>,
}

/// A stretch that was put aside.
pub(super) struct Aside {
    pub(super) span: Span,
    /// of a stretch that begins a line and is all blanks: its first word after the [`MARKS`]; of a signature, the declared name
    pub(super) declares: Option<String>,
}

const MARKS: [&str; 8] = [
    "pub",
    "unfoldable",
    "abbrev",
    "instance",
    "pattern",
    "axiom",
    "data",
    "record",
];

/// What stands at the beginning of the blanks.
type With = &'static str;
const NOTHING: With = "";
const HOLE: With = "?";
const HOLE_APART: With = " ?";

/// `None` if `written` parses, if it cannot be made to, or if a `use … syntax` line is at fault. `read` parses a text. The items are mended from the top: a try counts if
/// all down to the end of its item parses.
pub(super) fn mended(
    written: &str,
    read: &dyn Fn(&str) -> Result<(), SyntaxError>,
) -> Option<Mended> {
    let first = read(written).err()?;
    let left = std::cell::Cell::new(READINGS);
    let error_in = |text: &str| {
        left.set(left.get().saturating_sub(1));
        read(text).err()
    };
    let mut so_far = Mended {
        text: written.to_owned(),
        errors: Vec::new(),
        aside: Vec::new(),
    };
    let mut next = Some(first.clone());
    while let Some(mut error) = next.take_if(|it| it.kind != SyntaxErrorKind::ResourceLimit) {
        let (text, plain) = (&so_far.text, without_comments(&so_far.text));
        let lines = Lines::of(&plain);
        let item = |line: usize| lines.item_around(&plain, lines.0[line].start);
        // (the lexer's errors come before the parser's, wherever they stand, so look for an earlier one above)
        while let Some(line) = lines.blamed(error.span.start as usize)[0]
            && let above = lines.0[lines.outermost(line)].start
            && left.get() > 0
            && let Some(earlier) = error_in(&text[..above])
            && earlier.span.start < error.span.start
        {
            error = earlier;
        }
        let blamed = lines.blamed(error.span.start as usize);
        let at_fault = |line: &usize| error_in(&text[..item(*line).end]).is_some();
        let is_blank =
            |it: &Range<usize>| text.get(it.clone()).is_some_and(|it| it.trim().is_empty());
        // (a tab, say)
        let odd = Some(error.span.start as usize..error.span.end as usize).filter(is_blank);
        let odd = odd.map(|it| (lines.item_around(&plain, it.start).end, it, NOTHING));
        let by_lines = (blamed.into_iter().flatten().filter(at_fault)).flat_map(|line| {
            let end = item(line).end;
            tries(&plain, &lines, line).map(move |(stretch, with)| (end, stretch, with))
        });
        let found = (odd.into_iter().chain(by_lines))
            .filter(|(_, it, with)| !it.is_empty() && (*with != HOLE_APART || is_blank(it)))
            .take_while(|_| left.get() > 0)
            .find_map(|(end, stretch, with)| {
                let tried = put_aside(text, &stretch, with);
                let parses = error_in(&tried[..end.max(stretch.end)]).is_none();
                (parses && tried != *text).then_some((tried, stretch, with))
            });
        let Some((tried, stretch, with)) = found else {
            next = Some(error);
            break;
        };
        // (a `use … syntax` line can't be put aside: the text below would parse differently)
        let mut words = plain[stretch.clone()].split(|c: char| !c.is_alphabetic());
        if with == NOTHING && words.any(|it| it == "use") && words.any(|it| it == "syntax") {
            return None;
        }
        let is_an_item = with == NOTHING && lines.0.iter().any(|it| it.start == stretch.start);
        let is_a_mark = |word: &&str| MARKS.contains(word);
        let declares = (plain[stretch.clone()].split_whitespace()).find(|word| !is_a_mark(word));
        let span = Span::new(stretch.start, stretch.end);
        (so_far.aside).retain(|it| it.span.start < span.start);
        so_far.aside.push(Aside {
            span,
            declares: declares.filter(|_| is_an_item).map(str::to_owned),
        });
        if !so_far.errors.contains(&error) {
            so_far.errors.push(error);
        }
        next = error_in(&tried);
        so_far.text = tried;
    }
    let Some(error) = next else {
        return Some(so_far);
    };
    // (no try held: all from this top-level item on is put aside)
    let plain = without_comments(&so_far.text);
    let lines = Lines::of(&plain);
    let line = lines.blamed(error.span.start as usize)[0]?;
    let rest = lines.0[lines.outermost(line)].start..written.len();
    so_far.text = put_aside(&so_far.text, &rest, NOTHING);
    read(&so_far.text).ok()?;
    let span = Span::new(rest.start, rest.end);
    (so_far.aside).retain(|it| it.span.start < span.start);
    let declares = None;
    so_far.aside.push(Aside { span, declares });
    so_far.errors.push(error);
    Some(so_far)
}

/// `text` with blanks for its comments, except an unclosed `{-`.
pub(super) fn without_comments(text: &str) -> String {
    let mut plain = text.as_bytes().to_vec();
    let ends = |(_, it): &(_, _)| *it != crate::token::Comment::Block { closed: false };
    for (at, _) in crate::token::comments(text, 0, text.len()).filter(ends) {
        let bytes = plain[at.start as usize..at.end as usize].iter_mut();
        bytes.filter(|it| **it != b'\n').for_each(|it| *it = b' ');
    }
    String::from_utf8(plain).expect("whole characters were replaced")
}

fn put_aside(text: &str, stretch: &Range<usize>, with: With) -> String {
    let blank = |byte: u8| if byte == b'\n' { '\n' } else { ' ' };
    let mut blanks: String = text[stretch.clone()].bytes().map(blank).collect();
    blanks.replace_range(..with.len(), with);
    [&text[..stretch.start], &blanks, &text[stretch.end..]].concat()
}

/// The stretches to try where `line` is blamed, from it outward.
fn tries<'t>(
