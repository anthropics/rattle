










            format!("both (clause Q {given}r {number}) (")
            let number = format!("{}zero{}", "(suc ".repeat(k), ")".repeat(k));
        "\
        (t.status, t.steps.kernel)
        .collect();
        .map(|k| {
        let checked = check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        })
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(long.1 < 3 * short.1, "{short:?} at 12, {long:?} at 24");
    assert_eq!((short.0, long.0), (Status::Admitted, Status::Admitted));
    let (short, long) = (checked(12), checked(24));
    let (types, given) = ("ℕ → ".repeat(lead), "v ".repeat(lead));
    let clauses: String = (0..n)
    let close = ")".repeat(n);
    let lead = 70;
    let names: String = (0..lead).map(|k| format!("u{k} ")).collect();
    let text = format!(
    })
  a : ℕ
  b : ℕ
  suc : ℕ → ℕ
  tag : ℕ
  zero : ℕ
  → H (spec (norm (row zero v)) Q v v) → H (spec (norm (row (suc zero) v)) Q v v)
"
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! in place. Each `clause` takes a row whose `tag` it does not read, after seventy other arguments.
//! The false statements are core fixtures (`fixtures/reject/core`, `…TakenBackWalk…`): the elaborator would refuse them before the kernel.
//! Two calls whose arguments were found apart are unfolded where they stand, also when the walk along them outruns what one step decides
/// A walk that failed late would unfold `both`, which names the rest of the chain twice: the cost would double with each clause.
/// The status and the kernel's steps of `H (spec r …) → H (spec r' …)`, where `r` and `r'` differ in `tag` and `spec` has `n` clauses.
abbrev both : (ℕ → Type 0) → (ℕ → Type 0) → ℕ → Type 0
abbrev clause : (ℕ → ℕ → Type 0) → {types}Row → ℕ → ℕ → Type 0
abbrev norm : Row → Row
abbrev row : ℕ → ℕ → Row
abbrev spec : Row → (ℕ → ℕ → Type 0) → ℕ → ℕ → ℕ → Type 0
both P R m = (x : ℕ) → P x → R x → R (suc m)
clause Q {names}r k m = Q r.a k × Q r.b m
data ℕ : Type 0 where
fn checked(n: usize) -> (Status, u64) {
fn twice_the_clauses_cost_twice_the_steps() {
norm r = record {{ a = r.a; b = r.b; tag = r.tag }}
record Row : Type 0 where
row t v = record {{ a = v; b = v; tag = t }}
spec r Q v e = {clauses}Q e{close}
t : (Q : ℕ → ℕ → Type 0) (v : ℕ) (H : (ℕ → Type 0) → Type 0)
t Q v H h = h
use antt_elab::session::{Status, check_file};
}
}
