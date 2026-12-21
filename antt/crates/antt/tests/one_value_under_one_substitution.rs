// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value is not walked as a tree because a substitution is pending on it.

use antt_elab::session::{DeclReport, Status, check_file};

/// The report on `t`, whose text stands after ℕ's declaration.
fn report(t: String) -> DeclReport {
    let text = format!("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{t}");
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        checked
            .decls
            .into_iter()
            .find(|d| d.name == "t")
            .expect("t")
    })
}

/// The kernel's steps on `t`, which is admitted.
fn steps(t: String) -> u64 {
    let t = report(t);
    assert_eq!(t.status, Status::Admitted, "{t:?}");
    t.steps.kernel
}

fn nest(depth: usize, at: &str) -> String {
    format!("{}{at}{}", "g (".repeat(depth), ")".repeat(depth))
}

/// `uses` pairs of types whose boundaries read one composition on its face.
#[test]
fn both_sides_under_one_substitution() {
    let cost = |depth, uses: usize| {
        let side = "(i : 𝕀) → (ℕ [ m = 0 ↦ H zero ])";
        let each = |k| format!("  let c{k} : ({side}) → {side} = λ s. s in\n");
        steps(format!(
            "t : (g q : ℕ → ℕ) (x : 𝕀 → ℕ) (m : 𝕀) → ℕ\nt g q x m =\n  let H : ℕ → ℕ = hcom 0 1 (let e : ℕ = {} in λ y. q e) \
             [ m = 0 ↦ k. let e : ℕ = {} in λ y. q e ] in\n{}  zero\n",
            nest(depth, "x 0"),
            nest(depth, "x k"),
            (0..uses).map(each).collect::<String>()
        ))
    };
    let (small, large) = (cost(50, 10), cost(100, 20));
    assert!(2 * large < 5 * small, "kernel steps: {small}, {large}");
}

/// Two transports along one line, written apart. The line holds a call that names its argument twice, `depth` deep.
#[test]
fn a_call_made_outside_the_line() {
    let cost = |depth| {
        let e = format!(
            "{}x{}",
            "((λ (y : ℕ). c y y) ".repeat(depth),
            ")".repeat(depth)
