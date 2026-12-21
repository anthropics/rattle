// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An error's words show a closed number in digits (docs/elaborator/s4-bidirectional-rules.md, "A number is
//! shown as it is read"). These texts go the whole way: source in, the refusal's words out.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const NUMBERS: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

/// What the one refusal of `text`, checked after [`NUMBERS`], says.
fn refusal(text: &str) -> String {
    let src = format!("{NUMBERS}{text}");
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions::on(stack);
        let checked = check_file_with(&src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let refused: Vec<_> = (checked.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .collect();
        let [one] = refused[..] else {
            panic!("{} declarations are refused", refused.len())
        };
        one.errors.first().expect("an error").words().into_owned()
    })
}

/// Written out, the two numbers are alike for their first 2,730 constructors, and every display cuts them
/// long before that.
#[test]
fn two_numbers_that_differ_by_one_are_told_apart() {
    let said = refusal("abbrev wrong : Id ℕ 2731 2730\nwrong = refl\n");
    assert!(said.contains("2731") && said.contains("2730"), "{said}");
    assert!(!said.contains("suc"), "{said}");
    assert!(said.len() < 1_000, "{} bytes", said.len());
}

#[test]
fn the_zero_is_shown_as_0_and_an_open_term_by_its_constructors() {
    let said = refusal("abbrev wrong : (n : ℕ) → Id ℕ (suc (suc n)) zero\nwrong n = refl\n");
