// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a refusal of the kernel's points in a core text, and what it says.

use crate::session::kernel::core_session;
use antt_terms::{ErrorKind, StackBudget};
use antt_text::{FrontError, FrontErrorKind};

fn refused(src: &str) -> FrontError {
    let said = core_session(StackBudget::UNLIMITED).load(src);
    said.err().unwrap_or_else(|| panic!("accepted:\n{src}"))
}

fn rejection(src: &str) -> (FrontErrorKind, String) {
    let e = refused(src);
    (e.kind, e.message)
}

#[test]
fn a_refusal_points_at_the_term_that_is_at_fault() {
    let e = refused("A : Type 1\nA = Type 0\n\nU : Type 0\nU = Type 0\n");
    assert_eq!(e.kind, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    assert_eq!(e.pos, Some((5, 5)));
    let e = refused(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\none : ℕ\none = suc zero\n\nbad : ℕ\nbad = suc (one one)\n",
    );
    assert_eq!(e.kind, FrontErrorKind::Kernel(ErrorKind::ExpectedFunction));
    assert!(e.pos >= Some((9, 7)), "{e}");
}

/// A later component of a `×` names the fields as core text does, never by bare numerals.
#[test]
fn a_refusal_names_numbered_fields_as_the_text_does() {
    let (k, msg) = rejection(
        "Bad : (F : Type 0 → Type 0) → Type 1\nBad = λ F. (A : Type 0) × (a : F A) × F a\n",
    );
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    assert!(msg.contains("`\"1\"` has type `F \"0\"`"), "{msg}");
}

/// `Bin` is an item of the same text, and its `zero` makes ℕ's print by its sort.
#[test]
fn a_refusal_writes_a_shared_name_by_its_sort() {
    let (k, msg) = rejection(
