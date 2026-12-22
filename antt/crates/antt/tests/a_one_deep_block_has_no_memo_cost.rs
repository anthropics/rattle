







            "{long:?} steps at 16 calls, {short:?} at 8: the block is probably compiled through a memo"
            long.0 < 3 * short.0 && long.1 < 3 * short.1,
        );
        assert!(
        let (short, long) = (steps(8, stack), steps(16, stack));
    (same.steps.elaboration, same.steps.kernel)
    antt_terms::with_large_stack(|stack| {
    assert_eq!(same.status, Status::Admitted, "{same:?}");
    let checked = check_file_with(&text, CheckOptions::on(stack));
    let nest = |x: &str| format!("{}{x}{}", "ev (suc (".repeat(depth), "))".repeat(depth));
    let same = (checked.decls.iter().find(|d| d.name == "same")).expect("declared");
    let text = TEXT.replace("AT-A", &nest("a")).replace("AT-B", &nest("b"));
    });
  ev (suc n) = od n
  ev : ℕ → ℕ
  ev zero = zero
  od (suc n) = suc (ev n)
  od : ℕ → ℕ
  od zero = suc zero
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Compiled through a memo, a stuck call holds its argument twice, and the cost doubles with each level of the nest.
//! Cost guard: `rw` at a nest of calls of two `mutual` functions, each of which has fired a clause. The block's calls go one constructor down, so it is one eliminator.
/// The steps of the elaborator and of the kernel on `same`, at a nest of `depth` calls.
abbrev mutual
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
const TEXT: &str = "data ℕ : Type 0 where
fn a_nest_of_16_calls_costs_at_most_three_times_one_of_8() {
fn steps(depth: usize, stack: antt_terms::StackBudget) -> (u64, u64) {
infix 4 ◌≡◌
same : (a b : ℕ) → a ≡ b → AT-A ≡ AT-B
same a b e = rw e
use antt_elab::session::{CheckOptions, Status, check_file_with};
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
