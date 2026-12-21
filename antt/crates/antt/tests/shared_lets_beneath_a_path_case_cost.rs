







             judge puts it under a substitution (matches_sem.rs `put_under`, matches_sem/lets.rs)"
            "`f` took {steps} elaboration steps (bound 60,000; some 22,000 when set): a face's value is probably read back as a tree where the \
            "the fixture is this test's text at {IN_THE_FIXTURE} levels"
            .canonicalize()
            .decls
            .expect("the fixture beside crates/");
            .find(|d| d.name == "f")
            .iter()
            .join("../../fixtures/surface/accept/clauses/SharedLetsBeneathAPathCase.antt")
            .unwrap_or_else(|| panic!("no declaration f: {:?}", checked.decls));
            fixture.ends_with(&text(IN_THE_FIXTURE)),
            steps <= 60_000,
         data Q : Type 0 where\n  pt : Q\n  seg : (n : ℕ) (i : 𝕀) → Q [ i = 0 ↦ pt | i = 1 ↦ pt ]\n\n{text}"
         data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
         data T : Type 0 where\n  l : ℕ → T\n  n2 : T → T → T\n\n\
         f (loop i) zero = l zero\nf (loop i) (suc k) =\n{body}"
         f : S¹ → ℕ → T\n\
         f base zero = l zero\nf base (suc k) =\n{body}\
         g : Q → T\ng pt = spin {} leaf\n{cases}g (seg {} i) = leaf\n",
        "abbrev spin : ℕ → T → T\nspin z t = t\nspin (s n) t = spin n (spin n t)\n\n\
        "data ℕ : Type 0 where\n  z : ℕ\n  s : ℕ → ℕ\n\ndata T : Type 0 where\n  leaf : T\n  node : T → T → T\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "g : T → Q → (j : 𝕀) → T [ ]\ng a0 q = {lets}elim q [ pt ↦ λ j. a30 | seg z i ↦ λ j. a30 | seg (s m) i ↦ λ j. a30 ]\n"
        );
        );
        .collect();
        .collect();
        .map(|k| format!("g (seg {} i) = leaf\n", number(k, "z")))
        .map(|k| format!("let a{k} : T = node a{0} a{0} in ", k - 1))
        // (the fixture's path, for its project; the text is the deeper one)
        // measured: some 22,000 at this depth, 19,000 at depth 12; with the tree, 67,219 at depth 12 and twice that for each level more
        assert!(
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
        assert_eq!(g.status, antt_elab::session::Status::Admitted, "{g:?}");
        eprintln!("`f`: {steps} elaboration steps");
        g.steps.elaboration
        let _ = writeln!(body, "  let a{k} : T = n2 a{0} a{0} in", k - 1);
        let checked = antt_elab::session::check_file(&src, stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        let d = checked
        let fixture = std::fs::read_to_string(&path).expect("readable");
        let g = checked.decls.last().expect("g");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        let src = text(24);
        let steps = d.steps.elaboration;
        number(10, "z"),
        number(32, "m")
    )
    ));
    ));
    );
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|stack| {
    assert!(steps <= 100_000, "{steps} steps (some 30,000 when set)");
    assert!(steps <= 40_000, "{steps} steps (some 14,000 when set)");
    for k in 1..=levels {
    format!(
    let _ = writeln!(body, "  a{levels}");
    let cases: String = (0..32)
    let lets: String = (1..=30)
    let mut body = String::from("  let a0 : T = l k in\n");
    let number = |k: usize, of: &str| format!("{}{of}{}", "(s ".repeat(k), ")".repeat(k));
    let src = format!(
    let steps = steps_where_the_cube_is_bound_again(format!(
    let steps = steps_where_the_cube_is_bound_again(format!(
    }
    })
    });
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Cost guard: a clause body of nested shared `let`s in a function that has a path constructor's case. Beneath the case's cube every step of the compiler of
//! large value is read back as a graph instead, and what the graph shares is bound once before it is evaluated again.
//! matches carries the cube's faces through its substitution (`antt_matches::state::State::through`), and the judge substitutes in a value by way of its
//! read-back. A value keeps a `let`'s sharing and its read-back as a tree does not: twenty-four nested `let`s, each used twice, met the step limit so. A
//! sixteen million nodes (`descent_second_reading` held 64 GiB so). The fixture has the same text at thirteen levels.
//! The count is deterministic; the bound leaves room for a few more substitutions, each of which first
//! The text at twenty-four levels is made here and stands in no file: a program that sweeps the fixtures and reads a text as a tree would write out its
//! tries the tree for 4,096 steps, but not for a tree of the body.
/// The elaboration steps of `g`, which `text` declares. A split on `seg`'s field binds the case's cube again, at a new dimension.
/// The fixture's text, below its comment, with so many `let`s in each of the two bodies.
/// The value at a face holds a line, so it is evaluated again at the new dimension: with the `let`s around the match by name.
/// The value at a face holds no dimension, so it is kept: the call is computed once, and not once for each case.
const IN_THE_FIXTURE: usize = 13;
fn a_call_at_a_face_is_computed_once() {
fn a_faces_value_keeps_the_names_of_the_lets_around_the_match() {
fn shared_lets_beneath_a_path_case_are_carried_without_an_exponential_readback() {
fn steps_where_the_cube_is_bound_again(text: String) -> u64 {
fn text(levels: usize) -> String {
use std::fmt::Write as _;
use std::path::Path;
}
}
}
}
}
