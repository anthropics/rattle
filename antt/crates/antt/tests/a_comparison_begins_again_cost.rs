









             k : {p} → (f : (ℕ → ℕ) → ℕ) → {{{}r : ℕ}} → P {}→ Id ℕ r r → ℕ\nk P f x y = zero\n\n\
             t : {p} → (f : (ℕ → ℕ) → ℕ) → (u : ℕ) → P {}→ Id ℕ u u → ℕ\nt P f u x y = k P f x y\n",
            "abbrev g : ((ℕ → ℕ) → ℕ) → ℕ → ℕ → Two\ng f p r = record {{ first = p; rest = LONG }}\n\n\
            each(&|_| "(g f u u) ".into()),
            each(&|k| format!("(g f p{k} r) ")),
            each(&|k| format!("p{k} ")),
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord Two : Type 0 where\n  first : ℕ\n  rest : ℕ → ℕ\n\n{}",
        );
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        let checked = antt_elab::session::check_file(&text, stack);
        let each = |f: &dyn Fn(usize) -> String| (0..calls).map(f).collect::<String>();
        let p = format!("(P : {}Type 0)", each(&|_| "Two → ".into()));
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        let text = format!(
        steps(&text, 100)
        t.steps.elaboration
        text.replace("LONG", &long)
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(many < 12 * few, "{few} steps at 128 calls, {many} at 1,024");
    assert_eq!(steps(text, 100), steps(text, 1000));
    assert_eq!(steps(text, 100), steps(text, 1000));
    let (few, many) = (at(128), at(1024));
    let at = |calls: usize| {
    let long = "λ x. f (".repeat(depth) + "λ x. x" + &")".repeat(depth);
    let text = "\
    let text = "\
    let text = format!(
    })
    };
";
";
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `g`'s first field decides the blank, and its second is as long as the test makes it.
//! Cost guard: a comparison that unfolded two calls for want of a solution begins again once one is found.
/// `r` stays open meanwhile, so the rest is not left to the kernel.
/// `r`, which `g` does not use, stays open in each call, so a new run gains nothing. One for each call would cost the square of their number.
/// The elaborator's steps on `t`. `LONG` in `text` stands for a function of `depth` nested calls of `f`.
abbrev g : ((ℕ → ℕ) → ℕ) → ℕ → Two
abbrev g : ((ℕ → ℕ) → ℕ) → ℕ → Two
fn a_level_in_an_argument_costs_alike_however_long_the_body() {
fn many_calls_that_a_new_run_does_not_help_cost_in_proportion() {
fn steps(text: &str, depth: usize) -> u64 {
fn two_blanks_cost_alike_however_long_the_bodies() {
g f p = record { first = p; rest = LONG }
g f p = record { first = p; rest = LONG }
h = zero
h {ℓ} : ℕ
k : (P : Two → Two → Type 0) → (f : (ℕ → ℕ) → ℕ) → {p q r : ℕ} → P (g f p) (g f q) → Id ℕ r r → ℕ
k P f x y = zero
k P f x y = zero
k {ℓ} : (P : Two → Type 0) → (f : (ℕ → ℕ) → ℕ) → {r : ℕ} → P (g f (h {ℓ})) → Id ℕ r r → ℕ
t : (P : Two → Two → Type 0) → (f : (ℕ → ℕ) → ℕ) → (u v : ℕ) → P (g f u) (g f v) → Id ℕ u u → ℕ
t : (P : Two → Type 0) → (f : (ℕ → ℕ) → ℕ) → (u : ℕ) → P (g f (h {0})) → Id ℕ u u → ℕ
t P f u v x y = k P f x y
t P f u x y = k P f x y
}
}
}
}
