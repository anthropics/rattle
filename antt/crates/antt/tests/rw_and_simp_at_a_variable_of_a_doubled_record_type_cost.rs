// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard for a variable of a doubled type: `x : W40 T`, where `W(n+1) T = Wn T × Wn T`. The form of a goal that
//! `rw` and `simp` search is η-long, so each projection of `x`, of which there are over 2⁴⁰, is a position of `P x a`. Testing
//! each doubles the steps with each level: 21 levels met a limit of 10,000,000 steps. Now `rw` tests only the
//! projections that the endpoint's own last projections allow, and a round of `simp`, which has no endpoint, tests none.
//! The texts are made here and are no fixtures: other tests normalize every definition of
//! a fixture, and the normal form of `W40 T` has 2⁴⁰ leaves.

const PRELUDE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
    infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
    ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
    infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nm + zero = m\nm + suc n = suc (m + n)\n\n\
    zero-add : (n : ℕ) → zero + n ≡ n\nzero-add zero = λ i. zero\nzero-add (suc n) = λ i. suc (zero-add n i)\n\n";

const ADVICE: &str = "The walk probably tests every projection of the variable again, which doubles with each level of its type";

/// The elaboration steps of `t`, admitted, after the prelude and `W0` to `W40`.
fn steps_of(t: &str) -> u64 {
    let mut src = format!("{PRELUDE}abbrev W0 : Type 0 → Type 0\nW0 T = T\n\n");
    for n in 1..=40 {
        let below = format!("W{} T", n - 1);
        src += &format!("abbrev W{n} : Type 0 → Type 0\nW{n} T = {below} × {below}\n\n");
    }
    src += t;
    antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&src, stack);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        let admitted = antt_elab::session::Status::Admitted;
        assert_eq!(d.status, admitted, "`t` is well typed. {ADVICE}. {d:?}");
        d.steps.elaboration
    })
}

fn assert_under(what: &str, steps: u64, bound: u64, when_set: u64) {
    assert!(
        steps <= bound,
        "{what} took {steps} elaboration steps (bound {bound}; {when_set} when set). {ADVICE}"
    );
}

#[test]
fn rw_by_a_hypothesis_tests_no_projection_that_cannot_be_its_endpoint() {
    let steps = steps_of(
        "t : (T : Type 0) (x : W40 T) (A : Type 0) (a b : A) (e : a ≡ b) (P : W40 T → A → Type 0) → P x b → P x a\n\
         t T x A a b e P h = rw e h\n",
    );
    assert_under("`rw` by a hypothesis", steps, 1_400, 989);
}

#[test]
fn rw_by_a_lemma_tests_no_projection_that_cannot_be_an_instance() {
    let steps = steps_of(
        "t : (T : Type 0) (x : W40 T) (P : W40 T → ℕ → Type 0) (y : ℕ) → P x y → P x (zero + y)\n\
         t T x P y h = rw zero-add h\n",
    );
    assert_under("`rw` by a lemma", steps, 2_000, 784);
}

/// The endpoint is a projection of the variable, forty levels down, and is found.
#[test]
fn rw_finds_the_one_projection_that_is_its_endpoint() {
    let down = ".0".repeat(40);
    let steps = steps_of(&format!(
