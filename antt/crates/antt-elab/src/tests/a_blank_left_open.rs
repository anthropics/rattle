

































            !o.decided_by[0].slot_type.glued.contains('?'),
            "{PRELUDE}u : {}ℕ\nu {} = {body}\n",
            "{}",
            "{}",
            "ℕ → ".repeat(n),
            assert_eq!(status(c, "t"), Status::Admitted, "{body}");
            assert_eq!(status(c, "t"), Status::Admitted, "{body}");
            assert_eq!(status(c, "t"), Status::Unsolved, "{body}");
            assert_eq!(status(c, "t"), Status::Unsolved, "{body}");
            assert_eq!(status(c, "u"), Status::Admitted, "{text}")
            names.join(" ")
            o.decided_by[0].slot_type.glued
            u.steps.elaboration
            u.steps.elaboration < 3 * BLANKS * HYPOTHESES,
        "family _ (λ x b. zero)",
        "keep _ zero",
        "late1 _ (λ i. mkQ (p i))",
        "late1 _ (λ i. mkQ (p i))",
        "partial 0 _",
        "t : (k : ℕ) (p : Line) (s : Tr) → Tel {number} s\nt = λ k p s {}. {body}\n",
        "take (Fam (suc zero)) _",
        "take (Fam k) _",
        "take (p 1) _",
        "take (Sealed × One) _",
        "take (Sealed-family k) _",
        "take (ℕ × One) _",
        "take (ℕ × One) _",
        "take Sealed _",
        "take ℕ _",
        "u : (A : Type 0) → {arrows}ℕ\nu A {} = {body}\n",
        "u : (i : 𝕀) (x : Type 0 [ i = 0 ↦ One ]) → ℕ\nu i x = under i _ (mkQ x)\n",
        "u : (φ : 𝔽) → ℕ\nu φ = under-φ φ _ (mkQ (hcom 0 1 One [ φ ↦ j. One ]))\n",
        )
        );
        );
        // (under the face the composite is `One`)
        // (where `i = 0`, `x` is `One` by the boundary in its type)
        assert!(
        assert!(
        assert!(!o.ty.glued.contains('?'), "{}", o.ty.glued);
        assert_eq!(status(c, "u"), Status::Unsolved)
        assert_eq!(status(c, "u"), Status::Unsolved)
        assert_eq!(u.status, Status::Admitted);
        format!(
        format!("both (take One _) ({b})")
        hypotheses.join(" ")
        let body = (0..n / 10).fold("zero".to_string(), |b, _| format!("both (take ℕ _) ({b})"));
        let names = Vec::from_iter((0..n).map(|i| format!("x{i}")));
        let o = &t.obligations[0];
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        let u = c.decls.iter().find(|d| d.name == "u").expect("u");
        names.join(" ")
        with(&under_a_chain(26, body), move |c| {
        with(&under_a_chain(26, body), move |c| {
        with(&under_a_chain(3, body), move |c| {
        with(&under_a_chain(3, body), move |c| {
        with(text, move |c| {
        });
        });
        });
        });
        });
    "late0 _ (λ i. mkQ (p i))",
    "take (Fam zero) _",
    "take (One × One) _",
    "take (p 0) _",
    "take (ℕ → One) _",
    "take Named _",
    "take One _",
    )
    );
    // (`x`'s type is read at the walk, and mentions `i`)
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| f(&check_file_with(&src, CheckOptions::on(stack))))
    c.decls.iter().find(|d| d.name == name).expect(name).status
    const BLANKS: u64 = 300;
    const HYPOTHESES: u64 = 300;
    for body in [
    for body in [
    for body in WITH_ONE_ELEMENT {
    for body in WITH_ONE_ELEMENT {
    for text in [
    format!(
    let a_dimension = "u : (i : 𝕀) (p : Line) → ℕ\nu i p = take (p i) _\n";
    let arrows = "A → ".repeat(HYPOTHESES as usize);
    let body = (0..BLANKS).fold("zero".to_string(), |b, _| {
    let hypotheses: Vec<String> = (1..=depth).map(|i| format!("h{i}")).collect();
    let names: Vec<String> = (0..HYPOTHESES).map(|i| format!("x{i}")).collect();
    let number = (0..depth).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let read_at_the_walk = "u : (i : 𝕀) (x : Type 0 [ i = 0 ↦ One ]) → ℕ\nu i x = late _ (mkQ x)\n";
    let src = format!(
    let src = format!("{PRELUDE}{src}");
    super::growth::grows_less_than(20, [250, 1_000], Status::Unsolved, |n| {
    with(&src, |c| {
    with(&under_a_chain(1, "late1 _ (λ i. mkQ (p i))"), |c| {
    with(a_dimension, |c| {
    with(read_at_the_walk, |c| {
    }
    }
    }
    }
    }
    });
    });
    });
    });
    });
    });
  leaf : ℕ → Tr
  mkP : (s : Tr) → P s
  mkQ : (A : Type 0) → Q A
  node : Tr → Tr → Tr
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// (not in the audit build: its questions use the declaration's steps)
// (not in the audit build: its questions use the declaration's steps)
// (not in the audit build: its questions use the declaration's steps)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a blank that is left open costs under a chain of hypotheses that share a state.
/// `t = λ k p s h₁ … h_depth. body`
/// A blank at a type with one element is solved under 26 hypotheses too, and the text does not meet the step limit: to solve it, the blank's
/// A blank at a type with one element is solved, however it comes to that type, and its twin at another type is not.
/// A blank left open under 26 hypotheses is reported as unsolved and does not meet the step limit: neither the look for a type with one element
/// A chain of hypotheses over a state that each step mentions twice, so that the type of the k-th is a small graph and a tree of 2 ^ k.
/// Blanks at a type with one element, by the ways in which they come to that type.
/// context is entered three times, and none of the three may evaluate the chain's types, which nothing reads.
/// nor the print of the blank's type may walk the hypotheses' types as trees.
/// Open blanks under many binders cost no more than the product of the two numbers, which is what their types take to tell.
/// pays under three steps a binder in all, though its context is entered three times.
/// To enter a context counts no step of its own: at a hypothesis whose type is a variable, where evaluation counts none, a blank that is solved
/// What is reported of a blank is read through what was solved after the blank was made.
];
abbrev Fam : ℕ → Type 0
abbrev Line : Type 1
abbrev Named : Type 0
abbrev Tel : ℕ → Tr → Type 0
both : ℕ → ℕ → ℕ
both a b = a
const PRELUDE: &str = "\
const WITH_ONE_ELEMENT: [&str; 7] = [
data P : Tr → Type 0 where
data Q : Type 0 → Type 1 where
data Tr : Type 0 where
data ℕ : Type 0 where
Fam (suc n) = ℕ
Fam zero = One
family : (B : ℕ → Type 0) → ((x : ℕ) → B x → ℕ) → ℕ
family B f = zero
fn a_blank_at_a_type_with_one_element_is_still_solved() {
fn a_blank_left_open_under_a_chain_of_hypotheses_is_told() {
fn a_blank_with_one_element_is_solved_under_a_chain_of_hypotheses() {
fn a_blanks_type_is_printed_through_what_was_solved_later() {
fn entering_a_context_counts_no_step_of_its_own() {
fn open_blanks_under_many_binders_cost_their_product_at_most() {
fn status(c: &Checked, name: &str) -> Status {
fn under_a_chain(depth: usize, body: &str) -> String {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
keep : {A B : Type 0} → A → B → B
keep a b = b
late : {B : Type 0} → B → Q B → ℕ
late b q = zero
late0 : {B : 𝕀 → Type 0} → B 0 → ((i : 𝕀) → Q (B i)) → ℕ
late0 b q = zero
late1 : {B : 𝕀 → Type 0} → B 1 → ((i : 𝕀) → Q (B i)) → ℕ
late1 b q = zero
Line = (i : 𝕀) → Type 0 [ i = 0 ↦ One | i = 1 ↦ ℕ ]
Named = One
partial : (i : 𝕀) → (ℕ → [ i = 0 ] → One) → ℕ
partial i f = zero
record One : Type 0 where
Sealed : Type 0
Sealed = One
Sealed-family (suc n) = ℕ
Sealed-family : ℕ → Type 0
Sealed-family zero = One
take : (A : Type 0) → A → ℕ
take A a = zero
Tel (suc n) s = P s → Tel n (node s s)
Tel zero s = ℕ
under : (i : 𝕀) {B : Type 0} → ([ i = 0 ] → B) → Q B → ℕ
under i b q = zero
under-φ : (φ : 𝔽) {B : Type 0} → ([ φ ] → B) → Q B → ℕ
under-φ φ b q = zero
use crate::session::{CheckOptions, Checked, Status, check_file_with};
}
}
}
}
}
}
}
}
}
