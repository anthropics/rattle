














































                "this has type `(i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A | i = 1 ↦ A ]`"
                .collect::<Vec<_>>()
                .collect::<Vec<_>>(),
                .iter()
                .iter()
                .map(|e| e.message.to_string())
                .map(|o| o.origin.describe.clone())
            !said.contains("which stands as a type` its level"),
            "apart",
            "dead",
            "dead_inside",
            "either",
            "every",
            "inside",
            "lines",
            "meet",
            "subtypes",
            "used",
            "{:?} {:?}",
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{told}"
            ("apart", EK::BoundaryMismatch),
            ("coerced", EK::ExpectedType),
            ("function", EK::TypeMismatch),
            ("interval", EK::ExpectedType),
            ("mixed", EK::BoundaryMismatch),
            ("short", not_entailed),
            ("term", EK::TypeMismatch),
            ("waits", EK::CannotInfer),
            ),
            assert_eq!(refused(c, name), [], "{name}");
            assert_eq!(refused(c, name), [], "{name}");
            assert_eq!(refused(c, name), [], "{name}");
            assert_eq!(refused(c, name), [kind], "{name}");
            d.errors
            d.obligations
            said.contains(
            said.contains("an empty system cannot stand as a type here: it has no face"),
            said.contains("the universe level of this system, which stands as a type"),
            said.contains("this has type `hcom 0 1 A [ i = 0 ↦ k. A | i = 1 ↦ k. A ]`"),
            told.contains("the universe level of this composition, which stands as a type"),
        "\
        );
        );
        );
        );
        );
        );
        );
        ] {
        ] {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!said.contains("which stands as a type {"), "{said}");
        assert!(told.contains(shown), "{told}");
        assert_eq!(d.errors[0].kind, EK::CannotInfer);
        assert_eq!(refused(c, "apart"), [EK::BoundaryMismatch]);
        assert_eq!(refused(c, "apart"), [EK::BoundaryMismatch]);
        assert_eq!(refused(c, "high"), [EK::TypeMismatch]);
        assert_eq!(refused(c, "high").len(), 1);
        assert_eq!(refused(c, "low"), []);
        assert_eq!(refused(c, "pasted"), []);
        assert_eq!(refused(c, "short"), [not_entailed]);
        assert_eq!(refused(c, "term"), [EK::TypeMismatch]);
        for (name, kind) in [
        for name in [
        for name in ["one", "any", "up", "two", "line"] {
        for name in ["rev", "any", "over", "low"] {
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let d = c.decls.iter().find(|d| d.name == "loose").expect("loose");
        let d = c.decls.iter().find(|d| d.name == "loose").expect("loose");
        let d = c.decls.iter().find(|d| d.name == "none").expect("none");
        let g = c.decls.iter().find(|d| d.name == "g").expect("g");
        let not_entailed = EK::KernelRejected(antt_terms::ErrorKind::CofibrationNotEntailed);
        let not_entailed = EK::KernelRejected(antt_terms::ErrorKind::CofibrationNotEntailed);
        let said = d.errors[0].message.to_string();
        let said = d.errors[0].message.to_string();
        let said = d.errors[0].message.to_string();
        let said: String = d.errors.iter().map(|e| e.message.to_string()).collect();
        let told = format!(
        let told = g.goals[0].context_text();
        }
        }
        }
        }
    );
    d.errors.iter().map(|e| e.kind.clone()).collect()
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let shown = "[ i = 0 ∨ i = 1 ] → [ i = 0 ↦ 𝕀 → P 0 | i = 1 ↦ 𝕀 → P 1 ]";
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = format!(
    let src = src.to_string();
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    with(&src, move |c| {
    with(src, |c| assert_eq!(refused(c, "term"), [EK::TypeMismatch]));
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
  one two : Two
  → ((i : 𝕀) → hcom 0 1 (A 0) [ i = 0 ↦ k. A k | i = 1 ↦ k. A 0 ] [ i = 0 ↦ L 1 | i = 1 ↦ L 0 ]) → Unit {0}
"
";
";
";
";
";
";
";
";
";
";
";
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A system where a type is read, and a composition in the universe: antt prints such types, so it
//! reads them.
/// A composition in the universe is a type. Its level is the cap's: a number or a parameter. It may be the base of an extension type.
/// A face that is no type is refused.
/// A level that nothing decides is told as the composition's.
/// A level that nothing decides is told as the system's, with no list of level arguments to write after it.
/// A pretype under a disjunction is shown face by face, and what is shown is read back as that type.
/// A system whose faces are pretypes is a pretype. Where no two faces meet they need not be of one sort.
/// It has no face to cover the context.
/// It is held as any system is, each face is a type or a pretype, and the whole lies in no universe.
/// It is held to what a composition is held to anywhere: the cap is a type, and each tube starts at the cap.
/// It is held to what a system is held to anywhere: its faces cover the context, and agree where they meet.
/// Its universe is its faces'. The level may be a number or a parameter, the faces may be two types, and it may be the line of a `com`.
/// The kinds of `name`'s refusals; none if it is admitted.
/// Under no disjunction the sort that is claimed for it is used: the Π's universe is made of it.
/// What antt prints of such a signature is what was written.
/// What antt prints of such a type is what was written.
any A a i = [ i = 0 ↦ a | i = 1 ↦ a ]
any A i x = A
any {ℓ} : (A : Type ℓ) (a : A) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A | i = 1 ↦ A ]
any {ℓ} : (A : Type ℓ) (i : 𝕀) → hcom 0 1 A [ i = 0 ↦ k. A | i = 1 ↦ k. A ] → Type ℓ
apart : (A : Type 0) (a : A) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A | i = 1 ↦ (φ : 𝔽) → [ φ ] → A ]
apart : (A B : Type 0) (i : 𝕀) → hcom 0 1 A [ i = 0 ↦ k. B | i = 1 ↦ k. A ]
apart : (A B : Type 0) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → [ i = 0 ↦ A | j = 0 ↦ B ]
apart : (A B : Type 0) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → [ i = 0 ↦ 𝕀 → A | j = 0 ↦ 𝕀 → B ]
apart A a i = [ i = 0 ↦ a | i = 1 ↦ λ φ. [ φ ↦ a ] ]
apart A B i = ?
apart A B i j = ?
apart A B i j = ?
coerced : (A : Type 0) → (𝕀 → A) → 𝕀 → A
coerced A f = coe 0 1 (k. [ 0 = 0 ↦ 𝕀 → A ]) f
data Two : Type 0 where
dead : (A : Type 0) (i : 𝕀) → [ i = 0 ] → Type 0
dead A i = A → [ i = 0 ↦ A | i = 1 ↦ 𝕀 → A ]
dead_inside : (i : 𝕀) → [ 0 = 0 ↦ [ 1 = 0 ↦ 𝕀 → Two | 0 = 0 ↦ Two ] | i = 0 ↦ elim one [ one ↦ Two | two ↦ Two ] | 1 = 0 ↦ (x : Two) → [ x = 0 ↦ 𝕀 → Two ] ] → Two
dead_inside i x = x
either : (A : Type 0) (i j : 𝕀) → [ 0 = 0 ↦ 𝕀 → A | i = 0 ∨ j = 0 ↦ 𝕀 → _ ] → A
either A i j f = f 0
every : (A : Type 0) (a : A) (i : 𝕀) → [ i = 0 ] → [ ∀ j. i = 0 ∨ j = 1 ↦ 𝕀 → A ]
every A a i = λ k. a
f : (A : Type 0) (g : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A | i = 1 ↦ A ]) → ⊥
f : (A : Type 0) (i : 𝕀) (x : hcom 0 1 A [ i = 0 ↦ k. A | i = 1 ↦ k. A ]) → ⊥
f A g = g
f A i x = x
fn a_composition_in_the_universe_is_read_as_a_type() {
fn a_composition_is_printed_as_it_was_written() {
fn a_pretype_under_a_disjunction_reads_back_as_it_is_shown() {
fn a_system_of_pretypes_covers_agrees_and_lies_in_no_universe() {
fn a_system_of_pretypes_is_read_as_a_type() {
fn a_system_of_types_is_read_as_a_type() {
fn an_empty_system_is_still_refused() {
fn an_open_level_is_told_as_the_compositions() {
fn an_open_level_is_told_as_the_systems() {
fn each_face_is_a_type() {
fn it_is_printed_as_it_was_written() {
fn its_cap_is_a_type_and_its_tubes_meet_the_cap() {
fn its_faces_cover_and_agree() {
fn its_sort_is_its_faces() {
fn refused(c: &Checked, name: &str) -> Vec<EK> {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
function : Type 0 → Type 0
function A = A → [ 0 = 0 ↦ 𝕀 → A ]
g : (P : 𝕀 → Type 0) (i : 𝕀) (u : [ i = 0 ∨ i = 1 ] → 𝕀 → P i) → ⊥
g P i u = ?
high : (A : Type 1) (i : 𝕀) → Type 0
high : (A : Type 1) → Type 0
high A = (x : [ 0 = 0 ↦ A ]) → Unit {0}
high A i = (x : hcom 0 1 A [ i = 0 ↦ k. A | i = 1 ↦ k. A ]) → Unit {0}
inside : (A : Type 0) (a : A) → [ 0 = 0 ↦ let B : Type 0 = A in A → [ 0 = 0 ↦ 𝕀 → B ] ]
inside A a x k = a
interval : (A : Type 0) (i j : 𝕀) → [ i = 0 ] → [ i = 0 ↦ 𝕀 → A | j = 0 ↦ 𝕀 ]
interval A i j = ?
line : (A : Type 0) (a : A) (i : 𝕀) → A
line A a i = com 0 1 (k. [ 0 = 0 ↦ A ]) a [ i = 0 ↦ j. a ]
lines : (A B : Type 0) (a : A) (b : B) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ 𝕀 → A | i = 1 ↦ 𝕀 → B ]
lines A B a b i = [ i = 0 ↦ λ k. a | i = 1 ↦ λ k. b ]
loose : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ Unit | i = 1 ↦ Unit ]
loose : (i : 𝕀) → hcom 0 1 Unit [ i = 0 ↦ k. Unit | i = 1 ↦ k. Unit ]
loose i = ?
loose i = [ i = 0 ↦ tt | i = 1 ↦ tt ]
low : (A : Type 0) (i : 𝕀) → Type 0
low : (A : Type 0) → Type 0
low A = (x : [ 0 = 0 ↦ A ]) → A
low A i = (x : hcom 0 1 A [ i = 0 ↦ k. A | i = 1 ↦ k. A ]) → A
meet : (A : Type 0) (a : A) (i j : 𝕀) → [ i = 0 ] → [ i = 0 ↦ 𝕀 → A | j = 0 ↦ 𝕀 → _ ]
meet A a i j = λ k. a
mixed : (A : Type 0) (i j : 𝕀) → [ i = 0 ] → [ i = 0 ↦ A | j = 0 ↦ 𝕀 → A ]
mixed A i j = ?
none : (A : Type 0) → A → [ ]
none A a = ?
one : (a : Unit {0}) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ Unit {0} | i = 1 ↦ Unit {0} ]
one a i = [ i = 0 ↦ a | i = 1 ↦ tt ]
over : (A : 𝕀 → Type 0) (L : (i : 𝕀) → A i)
over A L p = tt
pasted : (P : 𝕀 → Type 0) (i : 𝕀) (u : [ i = 0 ∨ i = 1 ] → 𝕀 → P i) → {shown}
pasted P i u = u
rev : (A : 𝕀 → Type 0) (L : (i : 𝕀) → A i) (i : 𝕀) → hcom 0 1 (A 0) [ i = 0 ↦ k. A k | i = 1 ↦ k. A 0 ] → Unit {0}
rev A L i x = tt
short : (A : Type 0) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A ]
short : (A : Type 0) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ 𝕀 → A ]
short A i = ?
short A i = ?
subtypes : (A : Type 0) (a b : A) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A [ i = 0 ↦ a ] | i = 1 ↦ A [ i = 1 ↦ b ] ]
subtypes A a b i = [ i = 0 ↦ a | i = 1 ↦ b ]
term : (A : Type 0) → [ 0 = 0 ↦ (x : A) → [ x = 0 ↦ 𝕀 → A ] ]
term : (a : Unit {0}) (i : 𝕀) → hcom 0 1 a [ i = 0 ↦ k. a | i = 1 ↦ k. a ]
term : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ tt | i = 1 ↦ Unit {0} ]
term A = ?
term a i = ?
term i = ?
two : (A B : Type 0) (a : A) (b : B) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ A | i = 1 ↦ B ]
two A B a b i = [ i = 0 ↦ a | i = 1 ↦ b ]
up : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ↦ Type 0 | i = 1 ↦ Type 0 ]
up i = [ i = 0 ↦ Unit {0} | i = 1 ↦ ⊥ ]
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, check_file};
used : (A B : Type 0) (a : A) (b : B) → B
used A B a b = lines A B a b 1 0
waits : (A : Type 0) (i j : 𝕀) → [ i = 0 ] → [ i = 0 ↦ _ | j = 0 ↦ 𝕀 → A ]
waits A i j = ?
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
}
}
}
}
}
