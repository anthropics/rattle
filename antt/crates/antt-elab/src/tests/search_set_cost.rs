// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a call of `search L` pays for its list (spec §4.13, "What a set costs"), end to end.

use crate::elab::error::ElabErrorKind;
use crate::session::{Status, check_file};

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

axiom Le : ℕ → ℕ → Type 0
axiom Lt : ℕ → ℕ → Type 0
axiom Even : ℕ → Type 0
axiom le-trans : (a b c : ℕ) → Le a b → Le b c → Le a c
axiom le-of-lt : (a b : ℕ) → Lt a b → Le a b
axiom lt-trans : (a b c : ℕ) → Lt a b → Lt b c → Lt a c
axiom even-suc-suc : (n : ℕ) → Even n → Even (suc (suc n))
axiom even-zero : Even zero

abbrev AtMost : ℕ → ℕ → Type 0
AtMost a b = Le a b
"#;

/// The status of `it`, which `text` declares, and the steps of its elaboration.
fn asked(text: &str) -> (Status, u64) {
    let src = format!("{PRE}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        (d.status, d.steps.elaboration)
    })
}

const ALL: &str = "(le-trans, le-of-lt, lt-trans, even-suc-suc, even-zero)";

/// A lemma that no goal may fit is opened and no more: `dear`'s last argument has a type that takes a million steps to compute.
#[test]
fn premises_are_asked_only_of_the_lemmas_that_a_goal_may_fit() {
    let many = format!("{}suc zero{}", "dbl (".repeat(20), ")".repeat(20));
    let dear = format!(
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev Far : ℕ → Type 0\nFar zero = ℕ\nFar (suc n) = Far n\n\n\
         axiom Odd : ℕ → Type 0\naxiom dear : (n : ℕ) → Far ({many}) → Odd n\n\n"
    );
    let all = ALL.replace(')', ", dear)");
    for it in [
        // (a hypothesis closes the goal outright; the goals met are `Even …`; `Le`; a goal under a definition that unfolds to what a lemma ends in)
        "it : (a b : ℕ) → Le a b → Le a b\nit a b p",
        "it : Even (suc (suc zero))\nit",
        "it : (a b : ℕ) → Lt a b → Le a b\nit a b p",
        "it : (a b : ℕ) → Lt a b → AtMost a b\nit a b p",
    ] {
        let (status, steps) = asked(&format!("{dear}{it} = search {all}"));
        assert_eq!(status, Status::Admitted, "{it}");
        assert!(steps < 20_000, "{it}: {steps} steps");
    }
}

/// For `simp` and `rw` the question is asked at once, in the form's context. A side condition is asked where a place stands, which may be under a face, and there a listed fact's
/// type may take more arguments than it did: `w : (n : ℕ) → p n i` takes one, and two under `i = 0`. (Asked late, the two counts differed.)
#[test]
fn a_fact_of_simp_is_asked_in_the_forms_context() {
    let src = r#"infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

axiom Cond : ℕ → Type 0
axiom Q : ℕ → Type 0
axiom R : ℕ → Type 0
axiom f : ℕ → ℕ
axiom g : ℕ → ℕ

axiom eq2 : (n : ℕ) → (ℕ → Cond n) → f n ≡ g n

-- the fact's type has one argument here, and two under i = 0: the side condition's goal is a function type, so every lemma is tried
grows : (i : 𝕀) (p : (n : ℕ) → (ℕ → Cond n) ≡ Q n) (w : (n : ℕ) → p n i) (P : ([ i = 0 ] → ℕ) → Type 0) → P ([ i = 0 ↦ g zero ]) → P ([ i = 0 ↦ f zero ])
grows i p w P h = simp (eq2, w) h
"#;
    antt_terms::with_large_stack(move |_| {
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "grows")).expect("a report");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    });
}

/// No lemma of the list turns `Le` into `Lt`.
#[test]
fn a_call_that_no_search_proves_is_refused() {
    let text = format!("it : (a b : ℕ) → Le a b → Lt a b\nit a b p = search {ALL}");
    assert_eq!(asked(&text).0, Status::Rejected);
}

/// The heads are taken call by call. A goal that comes to what it is at last through more than 8 calls, one the unfolding of the other, is held against every lemma. (`Even n`, an
/// axiom's application, is a call too: so `C7` stands behind 8, and `C8` behind 9.)
#[test]
fn a_goal_behind_many_calls_is_held_against_every_lemma() {
    let chain = "abbrev C1 : ℕ → Type 0\nC1 n = Even n\n\nabbrev C2 : ℕ → Type 0\nC2 n = C1 n\n\nabbrev C3 : ℕ → Type 0\nC3 n = C2 n\n\nabbrev C4 : ℕ → Type 0\nC4 n = C3 n\n\nabbrev C5 : ℕ → Type 0\nC5 n = C4 n\n\nabbrev C6 : ℕ → Type 0\nC6 n = C5 n\n\nabbrev C7 : ℕ → Type 0\nC7 n = C6 n\n\nabbrev C8 : ℕ → Type 0\nC8 n = C7 n\n";
    let at = |c: &str| {
        asked(&format!(
