// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a clause body of nested shared `let`s in a function that has a path constructor's case. Beneath the case's cube every step of the compiler of
//! matches carries the cube's faces through its substitution (`antt_matches::state::State::through`), and the judge substitutes in a value by way of its
//! read-back. A value keeps a `let`'s sharing and its read-back as a tree does not: twenty-four nested `let`s, each used twice, met the step limit so. A
//! large value is read back as a graph instead, and what the graph shares is bound once before it is evaluated again.
//! The count is deterministic; the bound leaves room for a few more substitutions, each of which first
//! tries the tree for 4,096 steps, but not for a tree of the body.
//!
//! The text at twenty-four levels is made here and stands in no file: a program that sweeps the fixtures and reads a text as a tree would write out its
//! sixteen million nodes (`descent_second_reading` held 64 GiB so). The fixture has the same text at thirteen levels.

use std::fmt::Write as _;
use std::path::Path;

const IN_THE_FIXTURE: usize = 13;

/// The fixture's text, below its comment, with so many `let`s in each of the two bodies.
fn text(levels: usize) -> String {
    let mut body = String::from("  let a0 : T = l k in\n");
    for k in 1..=levels {
        let _ = writeln!(body, "  let a{k} : T = n2 a{0} a{0} in", k - 1);
    }
    let _ = writeln!(body, "  a{levels}");
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
         data T : Type 0 where\n  l : ℕ → T\n  n2 : T → T → T\n\n\
         f : S¹ → ℕ → T\n\
         f base zero = l zero\nf base (suc k) =\n{body}\
         f (loop i) zero = l zero\nf (loop i) (suc k) =\n{body}"
    )
}

#[test]
fn shared_lets_beneath_a_path_case_are_carried_without_an_exponential_readback() {
    antt_terms::with_large_stack(|stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures/surface/accept/clauses/SharedLetsBeneathAPathCase.antt")
            .canonicalize()
            .expect("the fixture beside crates/");
        let fixture = std::fs::read_to_string(&path).expect("readable");
        assert!(
            fixture.ends_with(&text(IN_THE_FIXTURE)),
            "the fixture is this test's text at {IN_THE_FIXTURE} levels"
        );
        // (the fixture's path, for its project; the text is the deeper one)
        let src = text(24);
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let d = checked
            .decls
            .iter()
