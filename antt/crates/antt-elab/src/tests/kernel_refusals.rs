







                crate::session::kernel::words(g, &all[0], kind).map(|it| it.kind)
             bad = λ a p q (i j : 𝕀). hcom 0 1 N [i = 1 ∧ j = 1 ↦ x. a | i = 0 ↦ k. p @ k | j = 0 ↦ k. q @ k] a\n",
            "`p k` has type `A`",
            "`q @ k` versus `p @ k`",
            "`u *` is applied to an argument",
            "a -- 2",
            "axiom bad : (P : N → N → Type 0) → P z (P z) -- 5\n",
            "axiom g : (N → N) → (B → N) → N\n\nbad : N\nbad = g (λ x. x) (λ x. x) -- 1\n",
            "bad : (a : N) (p q : Path N a a) (i j : 𝕀) → N\n\
            "bad : (A : Type 0) → ((i : 𝕀) → A) → A → A\nbad = λ A p a. coe 0 1 (k. p k) a\n",
            "bad : (A : Type 1) → A → 𝕀 → Type 1\nbad = λ A a (i : 𝕀). V i A A a\n",
            "bad : (n : N) → ((i : 𝕀) → N) → (x : n) → N\nbad = λ n f x. n\n",
            "bad : (N → B → N) → (N → N) → N → N\nbad = λ f g a. f (g a) a -- 2\n",
            "bad : (φ : 𝔽) (A : Type 0) → ([φ] → A) → [φ] → A\nbad = λ (φ : 𝔽) A u. λ [φ]. u * φ\n",
            "bad : Type 1\nbad = let x : Type 0 = Type 0 in N\n",
            "data D : Type 0 where\n  d : N → D\n",
            "expected to have type `Prim.Equiv {1} A A`",
            "n) → N",
            "P z) -- 5",
            "record R : Type 0 where\n  f : N\n",
            "Type 0 in N",
            "x) -- 1",
            InvalidSignature,
            let mut session = crate::session::kernel::core_session(stack);
            session.load(PRE).expect("the two types");
            session.scoped(text, |g, all, _| {
            Some(Internal),
            Some(Internal),
            TypeMismatch,
            })
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("axiom bad : (i : 𝕀) → Sub N [i = 0 ↦ N] → N\n", "N] → N"),
        ("axiom bad : Path N z N -- 4\n", "N -- 4"),
        ("bad : N\nbad = N\n", TypeMismatch, Some(TypeMismatch)),
        ("bad : N\nbad = t\n", TypeMismatch, None),
        ("good : N\ngood = s z\n", IllSorted, None),
        ("good : N\ngood = s z\n", TypeMismatch, Some(Internal)),
        ("record R : Type 0 where\n  f : N\n", IllSorted, None),
        (rest.lines().next().expect("a line").into(), e.message)
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        assert!(said.contains(shown), "{said}");
        assert_eq!(found, at, "{said}");
        assert_eq!(found, told, "{text} {kind:?}");
        let (found, said) = refused(text);
        let e = session.load(&src).expect_err("it is refused");
        let found = antt_terms::with_large_stack(move |stack| {
        let mut session = crate::session::kernel::core_session(stack);
        let rest = &src[e.span.expect("a place").0..];
        let said = refused(text).1;
        });
    "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata B : Type 0 where\n  t : B\n\n";
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert_eq!(at, "t", "{said}");
    assert_eq!(at, "z}", "{said}");
    for (text, at) in [
    for (text, kind, told) in [
    for (text, shown) in [
    let (at, said) = refused(&format!("bad : N\nbad = {open}t\n  {close}\n"));
    let (at, said) = refused(&format!("bad : Type 0\nbad = {{{fields}last : z}}\n"));
    let (open, close) = ("s (".repeat(100_000), ")".repeat(100_000));
    let fields = String::from_iter((0..30_000).map(|k| format!("f{k} : N; ")));
    let src = format!("{PRE}{text}");
    use antt_terms::ErrorKind::{IllSorted, Internal, InvalidSignature, TypeMismatch};
    }
    }
    }
    })
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The words and the place of what the kernel refuses in a core text, which the rules give on values (`values/denied.rs`).
/// A dimension has the name that its line or tube gives it, and an equivalence its level.
/// A no of what the rules take is a bug in antt; of a kind that is not theirs nothing is said.
/// A place that lies very deep is found in one walk.
/// Of equal texts the one is blamed that is refused.
/// So is one in a record type of very many fields.
/// The text at which `text` is refused, to the end of its line, and the words.
const PRE: &str =
fn a_deep_fault_is_walked_to_once() {
fn a_no_of_what_the_rules_take_is_a_bug() {
fn a_wide_record_type_is_walked_once() {
fn refused(text: &str) -> (String, String) {
fn the_place_goes_by_position() {
fn what_is_shown_is_named_as_in_the_text() {
}
}
}
}
}
}
