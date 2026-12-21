// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words and the place of what the kernel refuses in a core text, which the rules give on values (`values/denied.rs`).

const PRE: &str =
    "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata B : Type 0 where\n  t : B\n\n";

/// The text at which `text` is refused, to the end of its line, and the words.
fn refused(text: &str) -> (String, String) {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let mut session = crate::session::kernel::core_session(stack);
        let e = session.load(&src).expect_err("it is refused");
        let rest = &src[e.span.expect("a place").0..];
        (rest.lines().next().expect("a line").into(), e.message)
    })
}

/// Of equal texts the one is blamed that is refused.
#[test]
fn the_place_goes_by_position() {
    for (text, at) in [
        (
            "axiom g : (N → N) → (B → N) → N\n\nbad : N\nbad = g (λ x. x) (λ x. x) -- 1\n",
            "x) -- 1",
        ),
        (
            "bad : (N → B → N) → (N → N) → N → N\nbad = λ f g a. f (g a) a -- 2\n",
            "a -- 2",
        ),
        (
            "bad : Type 1\nbad = let x : Type 0 = Type 0 in N\n",
            "Type 0 in N",
        ),
        ("axiom bad : Path N z N -- 4\n", "N -- 4"),
        (
            "axiom bad : (P : N → N → Type 0) → P z (P z) -- 5\n",
            "P z) -- 5",
        ),
        ("axiom bad : (i : 𝕀) → Sub N [i = 0 ↦ N] → N\n", "N] → N"),
        (
            "bad : (n : N) → ((i : 𝕀) → N) → (x : n) → N\nbad = λ n f x. n\n",
            "n) → N",
        ),
    ] {
        let (found, said) = refused(text);
        assert_eq!(found, at, "{said}");
    }
}

/// A dimension has the name that its line or tube gives it, and an equivalence its level.
#[test]
fn what_is_shown_is_named_as_in_the_text() {
    for (text, shown) in [
        (
            "bad : (A : Type 0) → ((i : 𝕀) → A) → A → A\nbad = λ A p a. coe 0 1 (k. p k) a\n",
            "`p k` has type `A`",
        ),
        (
            "bad : (a : N) (p q : Path N a a) (i j : 𝕀) → N\n\
             bad = λ a p q (i j : 𝕀). hcom 0 1 N [i = 1 ∧ j = 1 ↦ x. a | i = 0 ↦ k. p @ k | j = 0 ↦ k. q @ k] a\n",
            "`q @ k` versus `p @ k`",
