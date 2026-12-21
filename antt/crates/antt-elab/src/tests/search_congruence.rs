// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search L` proves a path between two applications of one constructor by its arguments' paths (spec §4.13), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Status, check_file};

/// `back` stands for a round trip that is the identity by a lemma and not by computation.
const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data Temp : Type 0 where
  Off : Temp
  Cold : ℕ → Temp
  Both : ℕ → ℕ → Temp
  Wrap : Temp → Temp

back : ℕ → ℕ
back n = n

back-is : (n : ℕ) → back n ≡ n
unfolding back
back-is n = λ _. n

data Vec : ℕ → Type 0 where
  nil : Vec zero
  cons : (n : ℕ) → ℕ → Vec n → Vec (suc n)

data Sized : Type 0 where
  sized : (n : ℕ) → Vec n → Sized

data Box (A : Type 0) : Type 0 where
  box : A → Box A
"#;

/// The status of `it`, which `text` declares, and the kind of its first error.
fn verdict(text: &str) -> (Status, Option<EK>) {
    let src = format!("{PRE}\n{text}\n");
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
        (d.status, d.errors.first().map(|e| e.kind.clone()))
    })
}

#[test]
fn a_path_between_two_applications_of_one_constructor() {
    for text in [
        "it : (s : ℕ) → Cold (back s) ≡ Cold s\nit s = search back-is",
        // (two arguments, both of which differ; one of which is the same on both sides; under two constructors; with a parameter)
        "it : (s t : ℕ) → Both (back s) (back t) ≡ Both s t\nit s t = search back-is",
        "it : (s t : ℕ) → Both t (back s) ≡ Both t s\nit s t = search back-is",
        "it : (s : ℕ) → Wrap (Cold (back s)) ≡ Wrap (Cold s)\nit s = search back-is",
        "it : (s : ℕ) → box (back s) ≡ box s\nit s = search back-is",
        // (with a general congruence lemma in the list, which does not help: its conclusion `f x ≡ f y` has `f` at its head)
