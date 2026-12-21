// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What was computed before a blank was solved is kept, and what waited for the blank is computed once.

const NUMBERS: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

axiom P : ℕ → Type 0

";

/// The steps of elaborating `t`, which is admitted.
fn steps(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&format!("{NUMBERS}{text}"), stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        t.steps.elaboration
    })
}

/// One hypothesis is used at a type that is spelled another way, with a blank solved before each use.
#[test]
fn a_further_use_costs_little() {
    let at = |uses: usize| {
        let one = "and (id zero) p (q (again big) p) (";
        steps(format!(
            "\
abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

abbrev twice : ℕ → ℕ
twice n = add n n

abbrev again : ℕ → ℕ
again zero = zero
again (suc n) = suc (suc (again n))

abbrev big : ℕ
big = twice (twice (twice (twice (twice (twice (twice (twice (suc zero))))))))

axiom Q : (n : ℕ) → P n → Type 0
axiom q : (n : ℕ) (p : P n) → Q n p
axiom id : {{A : Type 0}} → A → A
axiom and : ℕ → (p : P (again big)) → Q (again big) p → ℕ → ℕ

