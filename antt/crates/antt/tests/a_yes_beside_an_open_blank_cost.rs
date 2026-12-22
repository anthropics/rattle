




                    "abbrev {name}{k} : Type 0 → Type 0\n{name}{k} M = {name}{0} M × {name}{0} M\n\n",
                    k - 1
                )
                format!(
            .collect();
            .map(|k| {
            })
         axiom uses : {{M : ℕ → Type 0}} → ((n : ℕ) → D{height} (M n) → E{height} (M n)) → ((n : ℕ) → M n) → ℕ\n\n\
         t : ℕ\nt = uses (λ n x. x) (λ (n : ℕ). n)\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev Same : Type 0 → Type 0\nSame A = A\n\n{}{}\
        assert!(t.steps.elaboration < 20_000, "{bottom}: {:?}", t.steps);
        assert_eq!(t.status, Status::Admitted, "{bottom}: {:?}", t.errors);
        c.decls.into_iter().find(|d| d.name == "t").expect("t")
        format!("abbrev {name}0 : Type 0 → Type 0\n{name}0 M = {bottom}\n\n{levels}")
        let c = check_file(&text, stack);
        let levels: String = (1..=height)
        let t = report(40, bottom);
        tower("D", "M → M"),
        tower("E", bottom)
    );
    antt_terms::with_large_stack(move |stack| {
    assert_eq!(t.status, Status::Rejected, "{:?}", t.steps);
    for bottom in ["M → M", "Same M → M"] {
    let t = report(40, "M → M → ℕ");
    let text = format!(
    let tower = |name: &str, bottom: &str| {
    }
    })
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! comparison is short only if what held is remembered, though the unifier had to say yes at the bottom.
//! Two towers of types that are equal by unfolding, over an implicit argument that only a later argument decides. Each level names the one below twice, so the
/// The report on `t`, with towers of `height` levels, the second over `bottom`.
/// The second tower's bottom names the blank bare, then under a call.
/// The towers differ at the bottom.
fn report(height: usize, bottom: &str) -> DeclReport {
fn what_differs_beside_an_open_blank_is_refused() {
fn what_held_beside_an_open_blank_is_not_compared_again() {
use antt_elab::session::{DeclReport, Status, check_file};
}
}
}
