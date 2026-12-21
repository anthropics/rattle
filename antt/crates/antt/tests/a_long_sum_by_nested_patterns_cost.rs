// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: three functions between a data type of n constructors and a sum of n units, `Unit ⊎ (Unit ⊎ (… ⊎ ⊥))`. `as-values` sends the i-th constructor to
//! `inr (inr (… (inl tt)))`, i deep. `make` and `beta` have a clause for every constructor, the i-th on the pattern `inr (inr (… (inl v)))`. (What a front end may generate for
//! `enum Big { V0, …, V(n-1) }`.)
//! The clauses compile to a nest of eliminators, and the eliminator at level j has the rest of the sum, n − j nodes, as a parameter.
//! A step of an eliminator must not cost the size of its parameters: then clause i costs i steps, and all the clauses the square of n, as
//! the text does.

use antt_elab::elab::Phase;
use antt_elab::session::{Status, check_file};

fn long_sum(n: usize) -> String {
    let inj = |i: usize, x: &str| format!("{}{x}{}", "inr (".repeat(i), ")".repeat(i));
    let mut s = String::from(
        "infixr 2 ◌⊎◌\ninfix 4 ◌≡◌\n\
         data ◌⊎◌ (A : Type 0) (B : Type 0) : Type 0 where\n  inl : A → A ⊎ B\n  inr : B → A ⊎ B\n\
         abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\
         abbrev rfl : {A : Type 0} {a : A} → a ≡ a\nrfl {a = a} = λ _. a\n\
         data Big : Type 0 where\n ",
    );
    for i in 0..n {
        s += &format!(" V{i}");
    }
    s += &format!(
        " : Big\nabbrev Choice : Type 0\nChoice = {}⊥{}\n",
        "Unit {0} ⊎ (".repeat(n),
        ")".repeat(n)
    );
    s += "abbrev as-values : Big → Choice\n";
    for i in 0..n {
        s += &format!("as-values V{i} = {}\n", inj(i, "inl tt"));
    }
    s += "abbrev make : Choice → Big\n";
    for i in 0..n {
        s += &format!("make ({}) = V{i}\n", inj(i, "inl v"));
    }
    s += &format!("make ({}) = absurd z\n", inj(n, "z"));
    s += "beta : (c : Choice) → as-values (make c) ≡ c\n";
    for i in 0..n {
