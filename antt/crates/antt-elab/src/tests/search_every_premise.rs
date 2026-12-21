// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search L` settles an argument that the goal does not show from every premise that shows it (spec §4.13, "Unknowns"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Status, check_file};

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → zero ≤ n
  s≤ : (m n : ℕ) → m ≤ n → suc m ≤ suc n

axiom ≤-trans : (a b c : ℕ) → a ≤ b → b ≤ c → a ≤ c

axiom Small : ℕ → Type 0
axiom Fits : ℕ → Type 0
axiom scaled : (i n : ℕ) → i ≤ n → Small n → Fits i
"#;

/// Whether a refusal of `it`, which `text` declares, tells of that last search; `it`'s status and the kind of its first error.
fn settled(text: &str) -> (usize, Status, Option<EK>) {
    let src = format!("{PRE}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        (
            super::search::passes_told(d, "every-premise"),
            d.status,
            d.errors.first().map(|e| e.kind.clone()),
        )
    })
}

/// `scaled i ?n`: the first premise, `i ≤ ?n`, is closed by `p : i ≤ n`, which gives the wrong `n`; it is the second, `Small ?n`, that tells `m`, and then `i ≤ m` holds
/// no unknown and transitivity proves it.
#[test]
fn a_later_premise_settles_what_the_first_settles_wrongly() {
    assert_eq!(
        settled(
            "it : (i n m : ℕ) → i ≤ n → n ≤ m → Small m → Fits i\nit i n m p q r = search (scaled, ≤-trans)"
        ),
        (0, Status::Admitted, None)
    );
}

/// It is a search of its own, made last and only at need: not where the first premise's ways lead on, and not where no rule keeps an unknown.
#[test]
fn that_search_is_made_last_and_only_at_need() {
    assert_eq!(
        settled("it : (i n : ℕ) → i ≤ n → Small n → Fits i\nit i n p r = search (scaled, ≤-trans)"),
