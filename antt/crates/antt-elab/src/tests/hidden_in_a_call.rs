// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `rw` finds no occurrence of an endpoint that the goal holds only in the clauses of a call which is stuck. The refusal names the definition
//! to put into the list, and with it there the rewrite goes through.

use crate::session::{
    CheckOptions, Checked, DeclReport, MemoryModules, Status, check_file_with, check_with,
};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc k) = k

pick : ℕ → ℕ → ℕ
pick n zero = half n
pick n (suc k) = k

infixl 6 ◌⊕◌
◌⊕◌ : ℕ → ℕ → ℕ
n ⊕ zero = half n
n ⊕ suc k = k

choose {ℓ} : {A : Type ℓ} → (ℕ → A) → ℕ → ℕ → A
choose f n zero = f (half n)
choose f n (suc k) = f k

lem : (q : (k : ℕ) → zero ≡ zero) (n m : ℕ) → zero ≡ zero
lem q n zero = q (half n)
lem q n (suc k) = q k

sel : ℕ → ℕ → ℕ → ℕ
sel n x zero = half n
sel n x (suc k) = x

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| check_file_with(&src, CheckOptions::on(stack)))
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

fn refusal(d: &DeclReport) -> String {
    let words = d.errors.iter().map(|e| e.words().into_owned());
    words.collect::<Vec<_>>().join("\n")
}

const NAMES_IT: &str = "The endpoint stands inside a call of `pick`, which the search left shut: put `pick` in the list as well, and that call is opened.";

#[test]
fn the_refusal_names_the_call_that_hides_the_endpoint() {
    let sig = "p : (n m : ℕ) → half n ≡ zero → pick n m ≡ pred m\nunfolding pick\n";
    let c = check(&format!("{sig}p n m e = rw e\n"));
    assert_eq!(decl(&c, "p").status, Status::Rejected);
    let said = refusal(decl(&c, "p"));
    assert!(
        said.contains("no occurrence of the path's left endpoint"),
        "{said}"
    );
    assert!(said.contains(NAMES_IT), "{said}");
    // what it says to write is admitted
    let c = check(&format!("{sig}p n m e = rw (e, pick)\n"));
    assert_eq!(
        decl(&c, "p").status,
        Status::Admitted,
        "{}",
        refusal(decl(&c, "p"))
    );
    // an operator, and a definition with a level parameter: named as they are written, and so admitted
    for (sig, name) in [
        (
            "p : (n m : ℕ) → half n ≡ zero → n ⊕ m ≡ pred m\nunfolding ◌⊕◌\np n m e = ",
            "◌⊕◌",
        ),
        (
            "p : (n m : ℕ) → half n ≡ zero → choose (λ x. x) n m ≡ pred m\nunfolding choose\np n m e = ",
            "choose",
