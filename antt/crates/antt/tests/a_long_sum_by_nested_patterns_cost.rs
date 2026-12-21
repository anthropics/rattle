





                .unwrap_or_else(|| panic!("the checked text has no declaration `{name}`"));
            "{what}: {small} at 32 constructors, {large} at 128: more than 17.6 times as many. The steps follow the square of n, as the text does. Does a step of an eliminator evaluate its parameters? See `Ev::waiting_argument` in crates/antt-terms/src/eval.rs"
            .expect("Phase::ALL holds Unification");
            10 * large <= 176 * small + 10 * WEIGHING,
            assert_eq!(d.status, Status::Admitted, "`{name}`: {:?}", d.errors);
            d.steps
            let d = (c.decls.iter().find(|d| d.name == name))
         abbrev rfl : {A : Type 0} {a : A} → a ≡ a\nrfl {a = a} = λ _. a\n\
         abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\
         data Big : Type 0 where\n ",
         data ◌⊎◌ (A : Type 0) (B : Type 0) : Type 0 where\n  inl : A → A ⊎ B\n  inr : B → A ⊎ B\n\
        " : Big\nabbrev Choice : Type 0\nChoice = {}⊥{}\n",
        ")".repeat(n)
        "infixr 2 ◌⊎◌\ninfix 4 ◌≡◌\n\
        "the kernel's steps for `beta`",
        "the kernel's steps for `make`",
        "the unifier's steps for `beta`",
        "Unit {0} ⊎ (".repeat(n),
        );
        [make.kernel, beta.kernel, beta.phases.0[unification]]
        assert!(
        let (make, beta) = (of("make"), of("beta"));
        let c = check_file(&long_sum(n), antt_terms::StackBudget::UNLIMITED);
        let of = |name: &str| {
        let unification = (Phase::ALL.iter().position(|p| *p == Phase::Unification))
        s += &format!(" V{i}");
        s += &format!("as-values V{i} = {}\n", inj(i, "inl tt"));
        s += &format!("beta ({}) = rfl\n", inj(i, "inl v"));
        s += &format!("make ({}) = V{i}\n", inj(i, "inl v"));
        };
    );
    );
    ];
    antt_terms::with_large_stack(move |_| {
    for ((what, small), large) in what.iter().zip(small).zip(large) {
    for i in 0..n {
    for i in 0..n {
    for i in 0..n {
    for i in 0..n {
    let (small, large) = (steps(32), steps(128));
    let inj = |i: usize, x: &str| format!("{}{x}{}", "inr (".repeat(i), ")".repeat(i));
    let mut s = String::from(
    let what = [
    s + &format!("beta ({}) = absurd z\n", inj(n, "z"))
    s += "abbrev as-values : Big → Choice\n";
    s += "abbrev make : Choice → Big\n";
    s += "beta : (c : Choice) → as-values (make c) ≡ c\n";
    s += &format!(
    s += &format!("make ({}) = absurd z\n", inj(n, "z"));
    }
    }
    }
    }
    }
    })
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `enum Big { V0, …, V(n-1) }`.)
//! `inr (inr (… (inl tt)))`, i deep. `make` and `beta` have a clause for every constructor, the i-th on the pattern `inr (inr (… (inl v)))`. (What a front end may generate for
//! A step of an eliminator must not cost the size of its parameters: then clause i costs i steps, and all the clauses the square of n, as
//! Cost guard: three functions between a data type of n constructors and a sum of n units, `Unit ⊎ (Unit ⊎ (… ⊎ ⊥))`. `as-values` sends the i-th constructor to
//! The clauses compile to a nest of eliminators, and the eliminator at level j has the rest of the sum, n − j nodes, as a parameter.
//! the text does.
/// Tables are weighed from time to time, at the cost of whatever is being done then.
/// Three counts at `n` constructors: the kernel's steps for `make`, the kernel's steps for `beta`, the unifier's steps for `beta`.
const WEIGHING: u64 = 5_000;
fn long_sum(n: usize) -> String {
fn steps(n: usize) -> [u64; 3] {
fn the_steps_grow_no_faster_than_the_text() {
use antt_elab::elab::Phase;
use antt_elab::session::{Status, check_file};
}
}
}
