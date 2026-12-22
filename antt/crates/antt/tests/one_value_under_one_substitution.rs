








                "{f} : (T : ℕ → Type 0) (w : ℕ → 𝕀 → ℕ) (e : ℕ) → T (w e 0) → T (w e 1)\n{f} T w e t = coe 0 1 (k. T (w e k)) t\n\n"
             [ m = 0 ↦ k. let e : ℕ = {} in λ y. q e ] in\n{}  zero\n",
             let c : (ℕ [ m = 0 ↦ H ]) → (ℕ [ m = 0 ↦ {} ]) = λ s. s in\n  zero\n",
             let H : ℕ = hcom 0 1 (g (x 0) (p j)) [ m = 0 ↦ k. g (x k) (p j) ] in\n{}{}  zero\n",
             t : (T : ℕ → Type 0) (w : ℕ → 𝕀 → ℕ) (x : ℕ) (a : T (w {e} 0)) → Path (T (w {e} 1)) (L T w {e} a) (M T w {e} a)\n\
             unfolding L M\nt T w x a = λ _. L T w {e} a\n",
            "((λ (y : ℕ). c y y) ".repeat(depth),
            ")".repeat(depth)
            "c : ℕ → ℕ → ℕ\nc zero y = y\nc (suc a) y = suc (c a y)\n\n{}{}\
            "t : (g : ℕ → ℕ → ℕ) (x : 𝕀 → ℕ) (a b : ℕ) (p : Path ℕ a b) (m j : 𝕀) → ℕ\nt g x a b p m j =\n  \
            "t : (g : ℕ → ℕ → ℕ) (x : 𝕀 → ℕ) (m : 𝕀) → ℕ\nt g x m =\n  let H : ℕ = hcom 0 1 {} [ m = 0 ↦ k. {} ] in\n  \
            "t : (g q : ℕ → ℕ) (x : 𝕀 → ℕ) (m : 𝕀) → ℕ\nt g q x m =\n  let H : ℕ → ℕ = hcom 0 1 (let e : ℕ = {} in λ y. q e) \
            "{}x{}",
            (0..uses).map(each).collect::<String>()
            )
            .decls
            .expect("t")
            .find(|d| d.name == "t")
            .into_iter()
            along("L"),
            along("M")
            e("0"),
            e("1")
            e("k"),
            format!(
            format!("  let {name} : (ℕ [ {face} ↦ H ]) → (ℕ [ {face} ↦ g (x 1) a ]) = λ s. s in\n")
            format!("{open}(x {x}){}", ")".repeat(depth))
            let open = "((λ (y : ℕ). g y y) ".repeat(depth);
            nest(depth, "x 0"),
            nest(depth, "x k"),
            same("c", "m = 0 ∧ j = 0"),
            same("d", face)
        ))
        ))
        ))
        ))
        );
        .status
        checked
        let along = |f| {
        let checked = check_file(&text, stack);
        let e = format!(
        let e = |x| {
        let each = |k| format!("  let c{k} : ({side}) → {side} = λ s. s in\n");
        let same = |name, face| {
        let side = "(i : 𝕀) → (ℕ [ m = 0 ↦ H zero ])";
        report(format!(
        steps(format!(
        steps(format!(
        steps(format!(
        };
        };
        };
    antt_terms::with_large_stack(move |stack| {
    assert!(2 * large < 5 * small, "kernel steps: {small}, {large}");
    assert!(2 * large < 5 * small, "kernel steps: {small}, {large}");
    assert!(2 * large < 5 * small, "kernel steps: {small}, {large}");
    assert_eq!(status("j = 0 ∧ m = 0"), Status::Admitted);
    assert_eq!(status("m = 0"), Status::Rejected);
    assert_eq!(t.status, Status::Admitted, "{t:?}");
    format!("{}{at}{}", "g (".repeat(depth), ")".repeat(depth))
    let (small, large) = (cost(20), cost(40));
    let (small, large) = (cost(50, 10), cost(100, 20));
    let (small, large) = (cost(8), cost(16));
    let cost = |depth, uses: usize| {
    let cost = |depth| {
    let cost = |depth| {
    let status = |face: &str| {
    let t = report(t);
    let text = format!("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{t}");
    t.steps.kernel
    })
    };
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A value is not walked as a tree because a substitution is pending on it.
/// `p j` under the tube's substitution is `a` where `j = 0`. What it came to there is not taken where `j` is free.
/// `uses` pairs of types whose boundaries read one composition on its face.
/// A composition's tube at its end, against the same term written there. Each level names its argument twice.
/// The kernel's steps on `t`, which is admitted.
/// The report on `t`, whose text stands after ℕ's declaration.
/// Two transports along one line, written apart. The line holds a call that names its argument twice, `depth` deep.
fn a_call_made_outside_the_line() {
fn both_sides_under_one_substitution() {
fn nest(depth: usize, at: &str) -> String {
fn one_side_under_a_substitution() {
fn report(t: String) -> DeclReport {
fn steps(t: String) -> u64 {
fn what_a_substitution_came_to_under_a_face_stays_there() {
use antt_elab::session::{DeclReport, Status, check_file};
}
}
}
}
}
}
}
