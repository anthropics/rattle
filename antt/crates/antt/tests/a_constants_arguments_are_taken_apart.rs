// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A comparison that must wait is taken apart under an axiom or a shut definition, as under a variable.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// Under an axiom or a shut definition the later places solve `q` and `a`, or show a mismatch. Not where the definition is open, and not
/// under a native operation.
#[test]
fn a_constants_arguments_are_taken_apart() {
    let (axiom, shut) = (
        "axiom H : ℕ → (ℕ → ℕ) → ℕ → Type 0",
        "H : ℕ → (ℕ → ℕ) → ℕ → Type 0\nH n q a = ℕ",
    );
    let sum = "axiom E : ℕ → Type 0\n\nabbrev H : ℕ → (ℕ → ℕ) → ℕ → Type 0\nH n q a = E (n + a)";
    for (head, last, line, status) in [
        (axiom, "x", "", Status::Admitted),
        (shut, "x", "", Status::Admitted),
        (axiom, "y", "", Status::Rejected),
        (shut, "y", "", Status::Rejected),
        (shut, "x", "unfolding H\n", Status::Unsolved),
        (sum, "x", "", Status::Unsolved),
    ] {
        let text = format!(
            "from Prim.Native.Nat use ℕ, ◌+◌\n\n{head}\n\n\
             test : ((q : ℕ → ℕ) (a : ℕ) → H (q a) q a) → (f : ℕ → ℕ) (x y : ℕ) → H (f x) f {last}\n{line}test lemma f x y = lemma _ _\n"
        );
        antt_terms::with_large_stack(move |stack| {
            let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL).select("nat");
            let options = CheckOptions {
                natives: natives.expect("nat is offered"),
                ..CheckOptions::on(stack)
            };
            let c = check_file_with(&text, options);
            let test = c.decls.iter().find(|x| x.name == "test").expect("test");
            assert_eq!(test.status, status, "{text}{:?}", test.errors);
        });
    }
}

/// `first` has a hole, so it does not compute yet. `first x x` and `first ? y` may be equal once both are filled, and the sketch keeps its goal.
#[test]
fn a_definition_with_holes_is_no_constant() {
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev first : ℕ → ℕ → ℕ\nfirst a b = ?\n\n\
         test : (P : ℕ → Type 0) (x y : ℕ) → P (first x x) → ℕ\ntest P x y p = let q : P (first ? y) = p in zero\n";
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
