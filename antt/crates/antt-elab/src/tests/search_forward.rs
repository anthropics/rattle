// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search L` runs a listed lemma of one premise forward (spec §4.13, "Forward"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

/// (status, first error kind, what the first error found) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → zero ≤ n
  s≤ : (m n : ℕ) → m ≤ n → suc m ≤ suc n
"#;

const CONJUNCTS: &str = r#"
data Bool : Type 0 where
  true false : Bool

data ⊥ : Type 0 where

record ⊤ : Type 0 where

abbrev T : Bool → Type 0
T true = ⊤
T false = ⊥

infixl 5 ◌&&◌
◌&&◌ : Bool → Bool → Bool
true && b = b
false && b = false

and-l : (a b : Bool) → T (a && b) → T a
unfolding ◌&&◌
and-l true b t = record {}
and-l false b t = t

and-r : (a b : Bool) → T (a && b) → T b
unfolding ◌&&◌
and-r true b t = t
and-r false b t = elim t [ ]

leb : ℕ → ℕ → Bool
leb zero n = true
leb (suc m) zero = false
leb (suc m) (suc n) = leb m n

leb→le : (m n : ℕ) → T (leb m n) → m ≤ n
unfolding leb
leb→le zero n t = z≤ n
leb→le (suc m) zero t = elim t [ ]
leb→le (suc m) (suc n) t = s≤ m n (leb→le m n t)
"#;

/// Whether a refusal of `it`, which `text` declares, tells of a search with what the listed lemmas yield forward; `it`'s verdict; its steps.
fn ran_forward(text: &str) -> (usize, (Status, Option<EK>, String), u64) {
    let src = format!("{PRE}{CONJUNCTS}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).unwrap_or_else(|| {
            panic!(
                "no report: {:?}",
                c.decls
                    .iter()
                    .map(|d| (&d.name, &d.errors))
                    .collect::<Vec<_>>()
            )
        });
        (
            super::search::passes_told(d, "forward"),
            verdict(&c, "it"),
            d.steps.elaboration,
        )
    })
}

/// How many facts the refused `search` of `text` records as yielded.
fn yielded(text: &str) -> Option<u64> {
    let (_, matter) = super::matter_decl::found(&format!("{PRE}{CONJUNCTS}\n{text}\n")).ok()?;
    let passes = matter["found"]["searched"]["passes"].as_array()?;
    passes.iter().find_map(|pass| pass["yielded"].as_u64())
}

/// A listed lemma of one premise that shows its other arguments is run forward from the hypotheses, and from what that yields, in a last search.
/// Backward, `and-l` leaves an argument that the goal does not show at each of three steps.
#[test]
fn a_listed_lemma_of_one_premise_is_run_forward() {
    for text in [
        "it : (a b c d : Bool) → T (a && b && c && d) → T a\nit a b c d t = search (and-l, and-r)",
        "it : (a b c d : Bool) → T (a && b && c && d) → T c\nit a b c d t = search (and-l, and-r)",
        "it : (a b c d : Bool) → T (a && b && c && d) → T b\nit a b c d t = search (and-l, and-r)",
        // (what it yields is a premise of another lemma; and a part of a pair that is built)
        "it : (m p : ℕ) (c d : Bool) → T (c && leb m p && d) → m ≤ p\nit m p c d t = search (and-l, and-r, leb→le)",
        "it : (a b c : Bool) → T (a && b && c) → T c × T a\nit a b c t = search (and-l, and-r)",
    ] {
        let (_, (status, kind, message), _) = ran_forward(text);
        assert_eq!(
            (status, kind),
            (Status::Admitted, None),
            "{text}: {message}"
        );
    }
}

/// The same where `&&` unfolds at the call, as the library's does: the premise `T (a && b)` is then stuck on the lemma's own argument `a`.
#[test]
fn forward_through_a_definition_that_unfolds() {
    for text in [
        "it : (a b : Bool) → T (a && b) → T b\nit a b t = search (and-l, and-r)",
        "it : (a b c d : Bool) → T (a && b && c && d) → T a\nit a b c d t = search (and-l, and-r)",
        "it : (a b c d : Bool) → T (a && b && c && d) → T c\nit a b c d t = search (and-l, and-r)",
    ] {
        let src = format!(
            "{PRE}{}\n{text}\n",
            CONJUNCTS
                .replace("\n◌&&◌ : Bool", "\nabbrev ◌&&◌ : Bool")
                .replace("unfolding ◌&&◌\n", "")
        );
        let (status, kind, message) = antt_terms::with_large_stack(move |_| {
            verdict(&check_file(&src, antt_terms::StackBudget::UNLIMITED), "it")
        });
        assert_eq!(
            (status, kind),
            (Status::Admitted, None),
            "{text}: {message}"
