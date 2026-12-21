// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Programs that read to the eye as a proof of `Empty` and say something else, because they hold a
//! character that cannot be seen, or that is drawn out of its place. Each must be refused at that
//! character with nothing admitted.
//!
//! They are Rust tests and not files under `fixtures/surface/reject/` because that gate's header
//! names the declaration that is rejected, which these programs do not reach. (`fixtures/reject/core/`
//! has such files for the core format, whose gate has a verdict for them.)

mod common;

use antt_elab::elab::error::ElabErrorKind;
use antt_elab::session::{CheckOptions, Checked, Status, check_file_with, check_path};
use antt_terms::StackBudget;
use std::path::Path;

fn check(stack: StackBudget, path: &Path, src: &str) -> Checked {
    let opts = CheckOptions::on(stack);
    check_path(path, src, opts)
}

/// [`check`] of a text that is no file.
fn check_text(stack: StackBudget, src: &str) -> Checked {
    let opts = CheckOptions::on(stack);
    check_file_with(src, opts)
}

/// `src` stops at its first `hidden`, with an error that names it, and admits nothing.
fn stops_at(checked: &Checked, src: &str, hidden: char) {
    let e = checked
        .stopped
        .as_ref()
        .unwrap_or_else(|| panic!("not stopped: {src:?}"));
    assert_eq!(e.kind, ElabErrorKind::Parse, "{}", e.message.finding());
    assert_eq!(e.span.start as usize, src.find(hidden).unwrap(), "{src:?}");
    let code = format!("U+{:04X}", u32::from(hidden));
    assert!(
        e.message.finding().contains(&code),
        "{}",
        e.message.finding()
    );
    assert!(checked.decls.is_empty(), "{:?}", checked.decls);
}

/// `·` stands for the hidden character: the second `Empty` is another name, and is `Bool`.
const SECOND_EMPTY: &str = "\
data Empty : Type 0 where

data Bool : Type 0 where
  true false : Bool

abbrev Empty· : Type 0
Empty· = Bool

abbrev bad : Empty·
bad = true
";

/// Here the blanks inside `Bool·→·Empty` are the hidden character, so the three words are one name.
const ONE_NAME: &str = "\
data Empty : Type 0 where

data Bool : Type 0 where
  true false : Bool

abbrev Bool·→·Empty : Type 0
Bool·→·Empty = Bool

abbrev bad : Bool·→·Empty
bad = true
";

#[test]
fn a_second_empty_that_ends_in_a_hidden_character_is_refused() {
    antt_terms::with_large_stack(|stack| {
        // a format control, a blank that is not white space, a default-ignorable code point with
        // no character assigned, a private-use one, a noncharacter
        for hidden in ['\u{1D173}', '\u{2800}', '\u{E0080}', '\u{E000}', '\u{FFFF}'] {
            let src = SECOND_EMPTY.replace('·', &hidden.to_string());
            stops_at(&check_text(stack, &src), &src, hidden);
        }
        // with a visible character in its place the program is in order, so it is the character
        // that the runs above refuse
        let checked = check_text(stack, &SECOND_EMPTY.replace('·', "'"));
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(
            checked.decls.iter().all(|d| d.status == Status::Admitted),
            "{:?}",
            checked.decls
        );
    });
}

#[test]
fn three_words_joined_by_blanks_that_are_not_white_space_are_refused() {
    antt_terms::with_large_stack(|stack| {
        for hidden in ['\u{2800}', '\u{3164}', '\u{1D159}'] {
            let src = ONE_NAME.replace('·', &hidden.to_string());
            stops_at(&check_text(stack, &src), &src, hidden);
        }
        let checked = check_text(stack, &ONE_NAME.replace('·', "-"));
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(
            checked.decls.iter().all(|d| d.status == Status::Admitted),
            "{:?}",
            checked.decls
        );
    });
}

/// Two right-to-left letters, and no control character. A display draws the last line but one as
/// `abbrev bad : \u{5D1} -- \u{5D0}`, with the type and the comment in each other's place: a proof of `Empty`.
#[test]
fn right_to_left_letters_that_swap_a_type_and_a_comment_are_refused() {
    antt_terms::with_large_stack(|stack| {
        let src = "\
data Empty : Type 0 where

data Bool : Type 0 where
  true false : Bool

abbrev \u{5D0} : Type 0
\u{5D0} = Bool

abbrev \u{5D1} : Type 0
\u{5D1} = Empty

abbrev bad : \u{5D0} -- \u{5D1}
bad = true
";
        stops_at(&check_text(stack, src), src, '\u{5D0}');
        // the mathematical alef and bet are left-to-right characters, and stay names
        let symbols = src.replace('\u{5D0}', "ℵ").replace('\u{5D1}', "ℶ");
        let checked = check_text(stack, &symbols);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(
            checked.decls.iter().all(|d| d.status == Status::Admitted),
            "{:?}",
            checked.decls
        );
    });
}
