








         data Bin : Type 0 where\n  zero : Bin\n  twice : Bin → Bin\n\n\
         f : ℕ → ℕ\nf = λ n. n\nz : Bin\nz = f ℕ.zero\n",
        "Bad : (F : Type 0 → Type 0) → Type 1\nBad = λ F. (A : Type 0) × (a : F A) × F a\n",
        "data T : Type 0 where\n  a : T\n  b : T\n  sq : (i : 𝕀) → (j : 𝕀) → T [i = 0 ↦ a | j = 0 ↦ b]\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\none : ℕ\none = suc zero\n\nbad : ℕ\nbad = suc (one one)\n",
        "t : (i : 𝕀) → (a : 𝕀 → N) → Ext (i. N) [i = 0 ↦ a i@1]\nt = λ (i : 𝕀). λ a. ⟨i⟩ a i\n";
        "{msg}"
        "{said}"
        FrontErrorKind::Kernel(ErrorKind::BoundaryMismatch),
        kind,
        msg.contains("`P y' y'`") && msg.contains("`P y' y`"),
    (e.kind, e.message)
    );
    );
    );
    );
    );
    );
    assert!(
    assert!(e.pos >= Some((9, 7)), "{e}");
    assert!(msg.contains("`\"1\"` has type `F \"0\"`"), "{msg}");
    assert!(msg.contains("`a 0` versus `a i`"), "{msg}");
    assert!(msg.contains("`f ℕ.zero` has type `ℕ`"), "{msg}");
    assert!(msg.contains("has type `P x x`"), "{msg}");
    assert!(msg.contains("has type `P x' x'`"), "{msg}");
    assert!(said.contains("`a` versus `b`"), "{said}");
    assert_eq!(
    assert_eq!(e.kind, FrontErrorKind::Kernel(ErrorKind::ExpectedFunction));
    assert_eq!(e.kind, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    assert_eq!(e.pos, Some((5, 5)));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    let (_, msg) = rejection(&format!("{head}{text}"));
    let (_, msg) = rejection(&format!("{head}{text}"));
    let (_, msg) = rejection(&format!("{head}{text}"));
    let (_, msg) = rejection(&format!("{head}{text}"));
    let (k, msg) = rejection(
    let (k, msg) = rejection(
    let (kind, said) = rejection(
    let e = refused(
    let e = refused("A : Type 1\nA = Type 0\n\nU : Type 0\nU = Type 0\n");
    let e = refused(src);
    let head = "data N : Type 0 where\n  z : N\n\ndata P (m : N) (n : N) : Type 0 where\n\ny : N\ny = z\n\n";
    let said = core_session(StackBudget::UNLIMITED).load(src);
    let text =
    let text = "t : (a : N) → (b : N) → P a a → P b b\nt = λ x x q. q\n";
    let text = "t : (a : N) → N → P a a → P a y\nt = λ x _ q. q\n";
    let text = "t : (a : N) → P a a → P a y\nt = λ y q. q\n";
    said.err().unwrap_or_else(|| panic!("accepted:\n{src}"))
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Where a refusal of the kernel's points in a core text, and what it says.
/// `Bin` is an item of the same text, and its `zero` makes ℕ's print by its sort.
/// A kernel refusal names variables as the text does, and alike in each term that it shows.
/// A later component of a `×` names the fields as core text does, never by bare numerals.
/// is refused.
/// The refusal of a data declaration names the declaration's own constructors, which nothing holds any more once it
fn a_refusal_names_each_variable_once_and_as_the_text_does() {
fn a_refusal_names_numbered_fields_as_the_text_does() {
fn a_refusal_points_at_the_term_that_is_at_fault() {
fn a_refusal_writes_a_shared_name_by_its_sort() {
fn a_refused_data_declarations_own_names_are_printed() {
fn refused(src: &str) -> FrontError {
fn rejection(src: &str) -> (FrontErrorKind, String) {
use antt_terms::{ErrorKind, StackBudget};
use antt_text::{FrontError, FrontErrorKind};
use crate::session::kernel::core_session;
}
}
}
}
}
}
}
