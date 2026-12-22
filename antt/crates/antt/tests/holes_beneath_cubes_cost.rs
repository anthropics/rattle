




                    "{! !}".to_string()
                    n.clone()
                    numeral(k, "k")
                    numeral(k, "zero")
                "depth {depth}: {} elaboration steps, bound {bound}",
                &holes_beneath_two_circles(depth),
                antt_terms::StackBudget::UNLIMITED,
                d.steps.elaboration
                d.steps.elaboration < bound,
                let body = if first == "base" && second == "base" {
                let n = if k < depth {
                src.push_str(&format!("w {first} {second} {n} = {body}\n"));
                } else {
                } else {
                };
                };
            "({}{tail}{})",
            ")".repeat(k - 1)
            "suc (".repeat(k - 1) + "suc ",
            );
            );
            assert!(
            assert_eq!(d.goals.len(), 3 * (depth + 1));
            assert_eq!(d.status, Status::HasHoles, "{:?}", d.errors);
            for k in 0..=depth {
            let c = check_file(
            let d = c.decls.iter().find(|d| d.name == "w").expect("w");
            println!("depth {depth}: {} elaboration steps", d.steps.elaboration);
            }
         abbrev w : S¹ → S¹ → ℕ → ℕ\n",
         data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
        )
        for (depth, bound) in [(3, 900_000), (5, 5_000_000)] {
        for second in ["base", "(loop j)"] {
        format!(
        tail.to_string()
        }
        }
    );
    antt_terms::with_large_stack(|_| {
    for first in ["base", "(loop i)"] {
    if k == 0 {
    let mut src = String::from(
    src
    }
    }
    } else {
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! clauses are all holes. Each hole's boundary names the holes beneath the faces it meets, so
//! Cost guard: a function by clauses over two circles and a deep ℕ whose path-constructor
//! the cost grows with what a hole's placeholder is applied to (`MetaCxt::hole`).
/// `w : S¹ → S¹ → ℕ → ℕ` by clauses, ℕ matched `depth` constructors deep: the point clauses
/// return their ℕ argument, every clause with a `loop` in it is a hole.
fn holes_beneath_two_circles(depth: usize) -> String {
fn holes_in_every_path_clause_beneath_two_circles_are_all_reported_within_the_default_limit() {
fn numeral(k: usize, tail: &str) -> String {
use antt_elab::session::{Status, check_file};
}
}
}
