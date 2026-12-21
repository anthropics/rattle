// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A system where a type is read, and a composition in the universe: antt prints such types, so it
//! reads them.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// The kinds of `name`'s refusals; none if it is admitted.
fn refused(c: &Checked, name: &str) -> Vec<EK> {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    d.errors.iter().map(|e| e.kind.clone()).collect()
}

/// Its universe is its faces'. The level may be a number or a parameter, the faces may be two types, and it may be the line of a `com`.
#[test]
fn a_system_of_types_is_read_as_a_type() {
    let src = "\
one : (a : Unit {0}) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ Unit {0} | i = 1 ↦ Unit {0} ]
one a i = [ i = 0 ↦ a | i = 1 ↦ tt ]

any {ℓ} : (A : Type ℓ) (a : A) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A | i = 1 ↦ A ]
any A a i = [ i = 0 ↦ a | i = 1 ↦ a ]

up : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ Type 0 | i = 1 ↦ Type 0 ]
up i = [ i = 0 ↦ Unit {0} | i = 1 ↦ ⊥ ]

two : (A B : Type 0) (a : A) (b : B) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A | i = 1 ↦ B ]
two A B a b i = [ i = 0 ↦ a | i = 1 ↦ b ]

line : (A : Type 0) (a : A) (i : 𝕀) → A
line A a i = com 0 1 (k. [ 0 = 0 ↦ A ]) a [ i = 0 ↦ j. a ]
";
    with(src, |c| {
        for name in ["one", "any", "up", "two", "line"] {
            assert_eq!(refused(c, name), [], "{name}");
        }
    });
}

/// What antt prints of such a signature is what was written.
#[test]
fn it_is_printed_as_it_was_written() {
    let src = "\
f : (A : Type 0) (g : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A | i = 1 ↦ A ]) → ⊥
f A g = g
";
    with(src, |c| {
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let said = d.errors[0].message.to_string();
        assert!(
            said.contains(
                "this has type `(i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A | i = 1 ↦ A ]`"
            ),
            "{said}"
        );
    });
}

/// It is held to what a system is held to anywhere: its faces cover the context, and agree where they meet.
#[test]
fn its_faces_cover_and_agree() {
    let src = "\
short : (A : Type 0) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A ]
short A i = ?

apart : (A B : Type 0) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → [ i = 0 ↦ A | j = 0 ↦ B ]
apart A B i j = ?
";
    with(src, |c| {
        let not_entailed = EK::KernelRejected(antt_terms::ErrorKind::CofibrationNotEntailed);
        assert_eq!(refused(c, "short"), [not_entailed]);
        assert_eq!(refused(c, "apart"), [EK::BoundaryMismatch]);
    });
}

/// A face that is no type is refused.
#[test]
fn each_face_is_a_type() {
    let src = "\
term : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ tt | i = 1 ↦ Unit {0} ]
term i = ?
";
    with(src, |c| assert_eq!(refused(c, "term"), [EK::TypeMismatch]));
}

/// Under no disjunction the sort that is claimed for it is used: the Π's universe is made of it.
#[test]
fn its_sort_is_its_faces() {
    let src = "\
low : (A : Type 0) → Type 0
low A = (x : [ 0 = 0 ↦ A ]) → A

high : (A : Type 1) → Type 0
high A = (x : [ 0 = 0 ↦ A ]) → Unit {0}
";
    with(src, |c| {
        assert_eq!(refused(c, "low"), []);
        assert_eq!(refused(c, "high").len(), 1);
    });
}

/// A level that nothing decides is told as the system's, with no list of level arguments to write after it.
#[test]
fn an_open_level_is_told_as_the_systems() {
    let src = "\
loose : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ Unit | i = 1 ↦ Unit ]
loose i = [ i = 0 ↦ tt | i = 1 ↦ tt ]
";
    with(src, |c| {
        let d = c.decls.iter().find(|d| d.name == "loose").expect("loose");
        let said: String = d.errors.iter().map(|e| e.message.to_string()).collect();
        assert!(
            said.contains("the universe level of this system, which stands as a type"),
            "{said}"
        );
        assert!(!said.contains("which stands as a type {"), "{said}");
        assert!(
            !said.contains("which stands as a type` its level"),
            "{said}"
        );
    });
}

/// It has no face to cover the context.
#[test]
fn an_empty_system_is_still_refused() {
    let src = "\
none : (A : Type 0) → A → [ ]
none A a = ?
";
    with(src, |c| {
        let d = c.decls.iter().find(|d| d.name == "none").expect("none");
        assert_eq!(d.errors[0].kind, EK::CannotInfer);
        let said = d.errors[0].message.to_string();
        assert!(
            said.contains("an empty system cannot stand as a type here: it has no face"),
            "{said}"
        );
    });
}

/// A system whose faces are pretypes is a pretype. Where no two faces meet they need not be of one sort.
#[test]
fn a_system_of_pretypes_is_read_as_a_type() {
    let src = "\
lines : (A B : Type 0) (a : A) (b : B) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ 𝕀 → A | i = 1 ↦ 𝕀 → B ]
lines A B a b i = [ i = 0 ↦ λ k. a | i = 1 ↦ λ k. b ]

used : (A B : Type 0) (a : A) (b : B) → B
used A B a b = lines A B a b 1 0

meet : (A : Type 0) (a : A) (i j : 𝕀) → [ i = 0 ] → [ i = 0 ↦ 𝕀 → A | j = 0 ↦ 𝕀 → _ ]
meet A a i j = λ k. a

subtypes : (A : Type 0) (a b : A) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A [ i = 0 ↦ a ] | i = 1 ↦ A [ i = 1 ↦ b ] ]
subtypes A a b i = [ i = 0 ↦ a | i = 1 ↦ b ]

apart : (A : Type 0) (a : A) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A | i = 1 ↦ (φ : 𝔽) → [ φ ] → A ]
apart A a i = [ i = 0 ↦ a | i = 1 ↦ λ φ. [ φ ↦ a ] ]

inside : (A : Type 0) (a : A) → [ 0 = 0 ↦ let B : Type 0 = A in A → [ 0 = 0 ↦ 𝕀 → B ] ]
inside A a x k = a

dead : (A : Type 0) (i : 𝕀) → [ i = 0 ] → Type 0
dead A i = A → [ i = 0 ↦ A | i = 1 ↦ 𝕀 → A ]

data Two : Type 0 where
  one two : Two

dead_inside : (i : 𝕀) → [ 0 = 0 ↦ [ 1 = 0 ↦ 𝕀 → Two | 0 = 0 ↦ Two ] | i = 0 ↦ elim one [ one ↦ Two | two ↦ Two ] | 1 = 0 ↦ (x : Two) → [ x = 0 ↦ 𝕀 → Two ] ] → Two
dead_inside i x = x
