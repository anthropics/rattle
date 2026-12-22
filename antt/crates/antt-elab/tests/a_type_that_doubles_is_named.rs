


            "data N : Type 0 where\n  zero : N\n\nt : 𝕀 → N\nt i = let T0 = N → N in {lets}{form} in zero\n"
            assert!(steps < 20_000, "{form}: {steps} steps");
            assert_eq!(t.status, Status::Admitted, "{form}: {:?}", t.errors);
            let checked = check_file(&text, stack);
            let steps = t.steps.elaboration + t.steps.kernel;
            let t = checked.decls.last().expect("t");
        "let C : Type 0 = hcom 0 1 T24 [ ] in let x : T24 → C = λ u. ([ ], u)",
        "let C : Type 0 = hcom 0 1 T24 [ i = 0 ↦ _. T24 ] in let x : C → T24 = λ u. cap u",
        "let x : (L : 𝕀 → Type 0) → hcom 0 1 (L 0 × T24) [ i = 0 ↦ j. L j × T24 ] → L 0 × T24 = λ L u. cap u",
        "let x : T24 → hcom 0 1 T24 [ ] = λ u. ([ ], u)",
        "let x : T24 → T24 = λ u. com 0 1 (_. T24) u [ ]",
        "let x : T24 → T24 = λ u. hcom 0 1 u [ i = 0 ↦ _. u ]",
        );
        .collect();
        .map(|k| format!("let T{k} = T{0} → T{0} in ", k - 1))
        // (the composite type is a `let` too, and these two need its parts)
        antt_terms::with_large_stack(move |stack| {
        let text = format!(
        });
    ] {
    for form in [
    let lets: String = (1..=24)
    }
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `hcom`, `com`, `cap` and a pair at a composite type carry their type into the term. Under `let`s that double a type the term names them.
/// Written out, `T24` has about 2 ^ 26 nodes.
fn each_form_is_cheap_under_24_lets() {
use antt_elab::session::{Status, check_file};
}
