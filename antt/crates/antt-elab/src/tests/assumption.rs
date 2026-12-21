// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `assumption L` proves a goal by its parts from what is at hand (spec §4.13), end to end.

use crate::session::{Status, check_file};

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

axiom P : ℕ → Type 0
axiom Q : (n : ℕ) → P n → Type 0
axiom p_one : P (suc zero)
axiom p_up : (n : ℕ) → P n → P (suc n)

axiom Any {ℓ} : Type 0
axiom any {ℓ} : Any {ℓ}
axiom both {ℓ} : Unit {ℓ} × P zero

abbrev first : ℕ → ℕ → ℕ
first a b = a

abbrev twice : ℕ → ℕ
twice zero = zero
twice (suc n) = suc (suc (twice n))

record In (n : ℕ) : Type 0 where
  here : P n
  next : P (suc n)

record Out (n : ℕ) : Type 0 where
  inner : In n
  again : P n

record Big : Type 1 where
  carrier : Type 0
  law : P zero

record Holds : Type 1 where
  big : Big
"#;

/// What is said of `it : goal`, proved by `proof`: nothing if it is admitted.
fn told_after(before: &str, goal: &str, proof: &str) -> (String, u64) {
    let src = format!("{PRE}\n{before}\nit : {goal}\nit {proof}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let said = d.errors.first().map(|e| e.message.to_string());
        assert_eq!(said.is_none(), d.status == Status::Admitted);
        (said.unwrap_or_default(), d.steps.elaboration)
    })
}

#[test]
fn a_record_above_type_0_is_entered_last_if_it_holds_no_type() {
    let before = "record Facts : Type 1 where
  some : (b : Big) × P zero
  n : ℕ
  here : P (suc zero)

record Around : Type 1 where
  it : Facts
  m : ℕ

record Further : Type 1 where
  around : Around
";
    for (goal, proof) in [
        ("Around → (b : Big) × P zero", "c = assumption"),
        ("Around → P (suc zero)", "= assumption"),
        ("Further → P (suc zero) × ℕ", "c = assumption"),
        ("Around → P (suc zero)", "c = first_of (assumption, hlevel)"),
        (
            "(c : Around) → (n : ℕ) × Path ℕ n c.m",
            "c = (assumption, λ _. c.m)",
        ),
    ] {
        assert_eq!(told_after(before, goal, proof).0, "", "{goal}");
    }
    let (said, _) = told_after(
        before,
        "Holds → Around → P zero × P zero",
        "h c = assumption",
    );
    assert_eq!(said, "");
    for call in ["assumption", "search (first (assumption) zero)"] {
        let proof = format!("c = (first_of ({call}, search zero), λ _. c.around.m)");
        let goal = "(c : Further) → (n : ℕ) × Path ℕ n c.around.m";
        assert_eq!(told_after(before, goal, &proof).0, "", "{call}");
    }
    let twice: String = (0..30)
        .map(|j| {
            format!(
                "record D{} : Type 1 where\n  l : D{j}\n  r : D{j}\n\n",
                j + 1
            )
        })
        .collect();
    let twice = format!("{before}\nabbrev D0 : Type 1\nD0 = Facts\n\n{twice}");
    let (said, steps) = told_after(&twice, "D30 → P (suc (suc zero))", "c = assumption");
    assert!(
        said.contains("here not `c.") && steps < 20_000,
        "{said} {steps}"
    );
    let (said, _) = told_after(before, "(Around → P (suc zero)) × P zero", "= assumption");
    assert!(said.contains("`P 0`"), "{said}");
    let (said, _) = told_after(before, "Holds → P zero", "h = assumption");
    assert!(said.contains("here not `h.big`"), "{said}");
}

#[test]
fn the_part_that_is_left_is_told_computed() {
    let (said, _) = told_after(
        "",
        "(n : ℕ) → P n → P n × P (twice (suc n))",
        "n p = assumption",
    );
    assert!(
        said.contains("computed, `P (twice (suc n))` reads `P (suc (suc (twice n)))`"),
        "{said}"
    );
}

/// Cost guard: a part of a goal that a long run computes holds the run's whole state.
#[test]
fn a_goal_is_not_read_back_where_nothing_is_open() {
    let run = "abbrev Run : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ → Type 0\nRun f zero x y = P (first zero x) × Unit {0}\nRun f (suc k) x y = Run f k (f x y) (f y x)\n";
    let goal = "(f : ℕ → ℕ → ℕ) (x y : ℕ) → P zero → Run f 200 x y";
    let steps = |by: &str| told_after(run, goal, &format!("f x y p = ({by}, tt)"));
    let (said, by_hand) = steps("p");
    assert_eq!(said, "");
    for by in ["search", "assumption"] {
        let (said, steps) = steps(by);
        assert!(
            said.is_empty() && steps < by_hand + 2_000,
            "{by}: {said} {steps}"
        );
    }
}

/// Cost guard: the proof of a pair is not read back at each pair around it.
#[test]
fn nested_pairs_cost_in_proportion() {
    let many = "abbrev Many : ℕ → Type 0\nMany zero = P zero\nMany (suc k) = P zero × Many k\n";
    let steps = |n| {
        let (said, steps) = told_after(many, &format!("P zero → Many {n}"), "p = assumption");
        assert_eq!(said, "");
        steps
    };
    let (one, two) = (steps(100), steps(200));
    assert!(two < one * 4, "{one}, then {two}");
}

#[test]
