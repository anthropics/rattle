// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a function by clauses over two circles and a deep ℕ whose path-constructor
//! clauses are all holes. Each hole's boundary names the holes beneath the faces it meets, so
//! the cost grows with what a hole's placeholder is applied to (`MetaCxt::hole`).

use antt_elab::session::{Status, check_file};

fn numeral(k: usize, tail: &str) -> String {
    if k == 0 {
        tail.to_string()
    } else {
        format!(
            "({}{tail}{})",
            "suc (".repeat(k - 1) + "suc ",
            ")".repeat(k - 1)
        )
    }
}

/// `w : S¹ → S¹ → ℕ → ℕ` by clauses, ℕ matched `depth` constructors deep: the point clauses
/// return their ℕ argument, every clause with a `loop` in it is a hole.
fn holes_beneath_two_circles(depth: usize) -> String {
    let mut src = String::from(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
         data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\
         abbrev w : S¹ → S¹ → ℕ → ℕ\n",
    );
    for first in ["base", "(loop i)"] {
        for second in ["base", "(loop j)"] {
            for k in 0..=depth {
                let n = if k < depth {
                    numeral(k, "zero")
                } else {
