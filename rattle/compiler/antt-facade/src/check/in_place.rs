











            continue;
            depth += i32::from(kind(*at).opens_bracket()) - i32::from(kind(*at).closes_bracket());
            depth == 0 && ends_the_line(at)
            errors.push(Error::in_file(file.location_id, range, message));
            found.push(span.start..span.end);
            let message = "this module needs a file of its own";
            let span = tokens.toks[index + 1].span;
        // A parameter's type can open a block of its own, by `do`.
        for range in names_in(&file.text).unwrap_or_default() {
        if !begins || !matches!(kind(index + 1), TokKind::Name | TokKind::QName) {
        if kind(end) == TokKind::Rw(Rw::Where) && kind(end + 2) != TokKind::VClose {
        let begins = matches!(kind(index), TokKind::Rw(Rw::Mod | Rw::Module));
        let end = (index..tokens.toks.len()).find(|at| {
        let mut depth = 0;
        matches!(kind(*index), TokKind::Rw(Rw::Where) | VOpen | VSep | VClose | Eof)
        return false;
        return true;
        return true;
        use TokKind::{Eof, VClose, VOpen, VSep};
        || text.contains(is_odd)
        || text.match_indices("mod").any(|(at, _)| !is_plainly_none(text, at))
        }
        }
        }
        })?;
    // A name ends the line, and the next line begins another declaration.
    below.len() < rest.len() && (next.is_empty() || next.len() < below.len() && begins_another)
    errors
    for (_, file) in files.filter(|(_, file)| may_have_one(&file.text)) {
    for index in 0..tokens.toks.len() {
    if !text.contains("where") {
    if ends_a_name || begins_a_name || is_in_comment {
    if rest.starts_with("_ ") || rest.starts_with(['{', '(', '⦃']) {
    let after = &text[at + "mod".len()..];
    let after = after.strip_prefix("ule").unwrap_or(after);
    let before = text[..at].rsplit('\n').next().unwrap_or_default();
    let begins_a_name = after.strip_prefix('-').unwrap_or(after).starts_with(is_in_name);
    let begins_another = next.starts_with(is_in_name) && !next.starts_with("where");
    let below = rest.trim_start_matches(is_in_name);
    let ends_a_name = before.strip_suffix(['-', '.']).unwrap_or(before).ends_with(is_in_name);
    let ends_the_line = |index: &usize| {
    let files = libraries.iter().flat_map(Library::files);
    let is_in_comment = before.trim_start().starts_with("-- ") && !before.contains('"');
    let is_in_name = |it: char| it.is_ascii_alphanumeric() || it == '_';
    let is_odd = |it: char| (it.is_control() || it.is_whitespace()) && !matches!(it, ' ' | '\n');
    let kind = |index: usize| tokens.toks.get(index).map_or(TokKind::Eof, |it| it.kind);
    let mut errors = Vec::new();
    let mut found = Vec::new();
    let next = below.trim_start_matches('\n');
    let rest = after.trim_start_matches(' ');
    let tokens = layout(text, lex(text).ok()?).ok()?;
    Some(found)
    text.contains("{-")
    }
    }
    }
    }
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The checks that read a file's lines know one module in each file.
/// An error for each named module that is written inside another's file.
/// file that antt can't read has none, and checking it says why.
/// For the letters `mod`, in a text with no block comment and no space but blanks and line ends.
/// It says no only if the text plainly has none, which spares most files the lexer.
/// The name in each `mod NAME .. where` that has lines below it. With none, the line is the file's own. A
fn is_plainly_none(text: &str, at: usize) -> bool {
fn may_have_one(text: &str) -> bool {
fn names_in(text: &str) -> Option<Vec<Range<u32>>> {
pub(crate) fn modules_in_place(libraries: &[Library]) -> Vec<Error> {
use antt_elab::layout::layout;
use antt_elab::token::lex;
use antt_elab::token::Rw;
use antt_elab::token::TokKind;
use crate::library::Library;
use crate::report::Error;
use std::ops::Range;
}
}
}
}
