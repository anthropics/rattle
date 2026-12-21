// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a comparison that unfolded two calls for want of a solution begins again once one is found.
//! `g`'s first field decides the blank, and its second is as long as the test makes it.

/// The elaborator's steps on `t`. `LONG` in `text` stands for a function of `depth` nested calls of `f`.
fn steps(text: &str, depth: usize) -> u64 {
    let long = "λ x. f (".repeat(depth) + "λ x. x" + &")".repeat(depth);
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord Two : Type 0 where\n  first : ℕ\n  rest : ℕ → ℕ\n\n{}",
        text.replace("LONG", &long)
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        t.steps.elaboration
    })
}

/// `r` stays open meanwhile, so the rest is not left to the kernel.
#[test]
fn two_blanks_cost_alike_however_long_the_bodies() {
    let text = "\
abbrev g : ((ℕ → ℕ) → ℕ) → ℕ → Two
g f p = record { first = p; rest = LONG }

k : (P : Two → Two → Type 0) → (f : (ℕ → ℕ) → ℕ) → {p q r : ℕ} → P (g f p) (g f q) → Id ℕ r r → ℕ
k P f x y = zero

t : (P : Two → Two → Type 0) → (f : (ℕ → ℕ) → ℕ) → (u v : ℕ) → P (g f u) (g f v) → Id ℕ u u → ℕ
t P f u v x y = k P f x y
";
    assert_eq!(steps(text, 100), steps(text, 1000));
}

