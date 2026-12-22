



















                matches!(w, "base" | "loop" | "S¹")
            "λ A a b p. λ i. p i",
            "λ A a s. λ i. s i i",
            "λ A a s. λ i. s i i",
            "λ A f g p x. λ i. p i x",
            .at_home(Default::default())
            .expect("pr");
            .knowing_implicits(Box::new(|_| None))
            .knowing_what_a_pattern_reads_as_an_item(Box::new(|w| {
            .map(|name| c.normal_form(name).unwrap_or_else(|_| panic!("{name}")))
            .term(&[], body);
            panic!("pr has a body")
            panic!("pr is a definition")
            }))
        "back' : (A : Type 0) (a b : A) → Prim.Path A a b → Prim.Path A a b
        "data ℕ : Type 0 where
        "{circle}\npr : (sq : Prim.Path (Prim.Path S¹ base base) (λ _. base) (λ _. base)) (r : 𝕀) (x : S¹) → S¹\npr = {shown}\n"
        "λ sq. λ (r : 𝕀). λ x. elim x as (λ x'. S¹) [ base ↦ base | loop i ↦ sq r i ]"
        .collect()
        .filter(|d| !d.errors.is_empty())
        .map(|d| d.name.clone())
        [
        ["back", "diag", "on", "twice"]
        ]
        crate::message::antt_syntax::term(&term)
        let antt_terms::globals::DefBody::Checked(body) = g.def(pr).expect("pr").body else {
        let g = s.globals();
        let mut s = crate::session::kernel::core_session(stack);
        let Some(antt_text::Item::Def(pr)) = s.items().last().copied() else {
        let term = antt_text::copy::Copier::of(g, stack)
        refused,
        s.load("pr : (sq : Path (Path S¹ base base) (⟨_⟩ base) (⟨_⟩ base)) (r : 𝕀) (x : S¹) → S¹\npr = λ sq (r : 𝕀) x. elim S¹ {0} (λ _. S¹) base (sq @ r) x\n")
        s.load(circle).expect("the circle");
        shown,
        shown,
        shown[0], shown[1], shown[2], shown[3]
        };
        };
    (c.decls.iter())
    );
    );
    );
    );
    );
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert_eq!(
    assert_eq!(
    assert_eq!(refused, ["never"]);
    assert_eq!(with(&again, refused), [""; 0]);
    assert_eq!(with(&again, refused), [""; 0]);
    let again = format!(
    let again = format!(
    let circle = "data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n";
    let decls = "abbrev back : (A : Type 0) (a b : A) → Prim.Path A a b → Prim.Path A a b
    let refused = with(
    let shown = antt_terms::with_large_stack(move |stack| {
    let shown = with(decls, |c| {
    let src = text.to_string();
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    });
    });
  suc : ℕ → ℕ
  zero : ℕ
",
",
";
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A path or a cube is applied to its dimensions like a function, `p i`: the surface language has one application, and antt prints that.
/// (`early`, `at-a-variable`) or a function (`a-function`). Where nothing ever tells it, it is refused.
/// A case of an `elim` whose method is a path and no abstraction is written applied to the dimension that the pattern names, `loop i ↦ p i`.
/// definition's place, is admitted at the definition's type. What is applied further just goes on, with no parentheses.
/// elaborates to an abstraction, so the term is read from core text.)
/// Here the method is itself a path applied, `sq r`, and the case just goes on: `loop i ↦ sq r i`, which antt reads. (A written case
/// The names of the declarations that were refused. Nothing may have stopped the file.
/// What antt prints where a λ's variable is the path, so that the text alone does not say that it is one; and each print, put in the
/// Where `q 0` is read while the type of `q` is still a metavariable, it waits, and is admitted once a later argument tells that type: a path
a-function : (g : ℕ → ℕ) → ℕ
a-function g = apply (λ q. q zero) g
abbrev apply : {X Y : Type 0} → (X → Y) → X → Y
abbrev diag : (A : Type 0) (a : A) → ((k l : 𝕀) → A [ k = 0 ↦ a | k = 1 ↦ a | l = 0 ↦ a | l = 1 ↦ a ]) → Prim.Path A a a
abbrev flip-apply : {X Y : Type 0} → X → (X → Y) → Y
abbrev on : (A : Type 0) (f g : A → A) → Prim.Path (A → A) f g → (x : A) → Prim.Path A (f x) (g x)
abbrev twice : (A : Type 0) (a : A) → Prim.Path (Prim.Path A a a) (λ i. a) (λ i. a) → Prim.Path A a a
apply f x = f x
at-a-variable : (p : Prim.Path ℕ zero zero) → (i : 𝕀) → ℕ
at-a-variable p i = apply (λ q. q i) p
back A a b p = λ i. p i
back' = {}
diag A a s = λ i. s i i
diag' : (A : Type 0) (a : A) → ((k l : 𝕀) → A [ k = 0 ↦ a | k = 1 ↦ a | l = 0 ↦ a | l = 1 ↦ a ]) → Prim.Path A a a
diag' = {}
early : (p : Prim.Path ℕ zero zero) → ℕ
early p = apply (λ q. q 0) p
flip-apply x f = f x
fn an_application_waits_for_the_type_of_what_is_applied() {
fn it_is_printed_as_it_is_written_and_the_print_is_read() {
fn refused(c: &Checked) -> Vec<String> {
fn the_body_of_a_case_that_is_written_applied_to_its_dimension_goes_on() {
fn with<R: Send + 'static>(text: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
late : (p : Prim.Path ℕ zero zero) → ℕ
late p = flip-apply p (λ q. q 0)
never : ℕ
never = apply (λ q. q 0) _
on A f g p x = λ i. p i x
on' : (A : Type 0) (f g : A → A) → Prim.Path (A → A) f g → (x : A) → Prim.Path A (f x) (g x)
on' = {}
twice A a s = λ i. s i i
twice' : (A : Type 0) (a : A) → Prim.Path (Prim.Path A a a) (λ i. a) (λ i. a) → Prim.Path A a a
twice' = {}
use crate::session::{Checked, check_file};
}
}
}
}
}
