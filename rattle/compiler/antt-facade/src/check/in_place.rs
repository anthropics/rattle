// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The checks that read a file's lines know one module in each file.

use std::ops::Range;

use antt_elab::layout::layout;
use antt_elab::token::Rw;
use antt_elab::token::TokKind;
use antt_elab::token::lex;

use crate::library::Library;
use crate::report::Error;

/// An error for each named module that is written inside another's file.
pub(crate) fn modules_in_place(libraries: &[Library]) -> Vec<Error> {
    let mut errors = Vec::new();
    let files = libraries.iter().flat_map(Library::files);
    for (_, file) in files.filter(|(_, file)| may_have_one(&file.text)) {
        for range in names_in(&file.text).unwrap_or_default() {
            let message = "this module needs a file of its own";
            errors.push(Error::in_file(file.location_id, range, message));
        }
    }
    errors
}

/// It says no only if the text plainly has none, which spares most files the lexer.
fn may_have_one(text: &str) -> bool {
    let is_odd = |it: char| (it.is_control() || it.is_whitespace()) && !matches!(it, ' ' | '\n');
    if !text.contains("where") {
        return false;
    }
    text.contains("{-")
        || text.contains(is_odd)
        || text.match_indices("mod").any(|(at, _)| !is_plainly_none(text, at))
}

/// For the letters `mod`, in a text with no block comment and no space but blanks and line ends.
fn is_plainly_none(text: &str, at: usize) -> bool {
    let is_in_name = |it: char| it.is_ascii_alphanumeric() || it == '_';
    let before = text[..at].rsplit('\n').next().unwrap_or_default();
    let after = &text[at + "mod".len()..];
    let after = after.strip_prefix("ule").unwrap_or(after);

    let ends_a_name = before.strip_suffix(['-', '.']).unwrap_or(before).ends_with(is_in_name);
