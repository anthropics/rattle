// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a blank that is left open costs under a chain of hypotheses that share a state.

use crate::session::{CheckOptions, Checked, Status, check_file_with};

/// A chain of hypotheses over a state that each step mentions twice, so that the type of the k-th is a small graph and a tree of 2 ^ k.
const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tr : Type 0 where
  leaf : ℕ → Tr
  node : Tr → Tr → Tr

data P : Tr → Type 0 where
  mkP : (s : Tr) → P s

record One : Type 0 where

abbrev Named : Type 0
Named = One

abbrev Fam : ℕ → Type 0
Fam zero = One
Fam (suc n) = ℕ

abbrev Line : Type 1
Line = (i : 𝕀) → Type 0 [ i = 0 ↦ One | i = 1 ↦ ℕ ]

Sealed : Type 0
Sealed = One

Sealed-family : ℕ → Type 0
Sealed-family zero = One
Sealed-family (suc n) = ℕ

both : ℕ → ℕ → ℕ
both a b = a

take : (A : Type 0) → A → ℕ
take A a = zero

partial : (i : 𝕀) → (ℕ → [ i = 0 ] → One) → ℕ
partial i f = zero

keep : {A B : Type 0} → A → B → B
keep a b = b

data Q : Type 0 → Type 1 where
  mkQ : (A : Type 0) → Q A

late : {B : Type 0} → B → Q B → ℕ
late b q = zero

late0 : {B : 𝕀 → Type 0} → B 0 → ((i : 𝕀) → Q (B i)) → ℕ
late0 b q = zero

late1 : {B : 𝕀 → Type 0} → B 1 → ((i : 𝕀) → Q (B i)) → ℕ
late1 b q = zero

under : (i : 𝕀) {B : Type 0} → ([ i = 0 ] → B) → Q B → ℕ
under i b q = zero

under-φ : (φ : 𝔽) {B : Type 0} → ([ φ ] → B) → Q B → ℕ
under-φ φ b q = zero

family : (B : ℕ → Type 0) → ((x : ℕ) → B x → ℕ) → ℕ
family B f = zero

abbrev Tel : ℕ → Tr → Type 0
Tel zero s = ℕ
Tel (suc n) s = P s → Tel n (node s s)

";

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{PRELUDE}{src}");
    antt_terms::with_large_stack(move |stack| f(&check_file_with(&src, CheckOptions::on(stack))))
}

fn status(c: &Checked, name: &str) -> Status {
    c.decls.iter().find(|d| d.name == name).expect(name).status
}

/// `t = λ k p s h₁ … h_depth. body`
fn under_a_chain(depth: usize, body: &str) -> String {
    let number = (0..depth).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let hypotheses: Vec<String> = (1..=depth).map(|i| format!("h{i}")).collect();
    format!(
        "t : (k : ℕ) (p : Line) (s : Tr) → Tel {number} s\nt = λ k p s {}. {body}\n",
        hypotheses.join(" ")
    )
}

/// A blank left open under 26 hypotheses is reported as unsolved and does not meet the step limit: neither the look for a type with one element
/// nor the print of the blank's type may walk the hypotheses' types as trees.
// (not in the audit build: its questions use the declaration's steps)
#[test]
fn a_blank_left_open_under_a_chain_of_hypotheses_is_told() {
    for body in [
        "take ℕ _",
        "take (Fam (suc zero)) _",
        "take (Fam k) _",
        "family _ (λ x b. zero)",
        "keep _ zero",
        "take Sealed _",
        "take (Sealed-family k) _",
        "take (ℕ × One) _",
        "take (Sealed × One) _",
        "late1 _ (λ i. mkQ (p i))",
        "partial 0 _",
    ] {
        with(&under_a_chain(26, body), move |c| {
            assert_eq!(status(c, "t"), Status::Unsolved, "{body}");
        });
    }
