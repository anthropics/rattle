





         abbrev both : {{A : Type {level}}} {{B : Type 0}} → A × B → ℕ\nboth p = zero\n\n\
         abbrev Far : ℕ → Type 0\nFar zero = ℕ\nFar (suc n) = Far n\n\n\
         abbrev far : ℕ\nfar = {far}\n\n\
         abbrev Two : ℕ → Type 0\nTwo b = ({found}) × ℕ\n\n\
         data Big (n : Far far) : Type 0 where\n  big : Big n\n\n\
         u : (b : ℕ) → Two b → ℕ\nu b x = suc (both x)\n"
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        assert!(u.steps.elaboration < 500, "{found}: {:?}", u.steps);
        assert_eq!(report(found, 1).status, Status::Rejected, "{found}");
        assert_eq!(u.status, Status::Admitted, "{:?}", u.errors);
        c.decls.into_iter().find(|d| d.name == "u").expect("u")
        let c = check_file(&text, stack);
        let u = report(found, 0);
    "Big zero",
    "elim b as (λ _. Type 0) [ zero ↦ Big zero | suc m ↦ ℕ ]",
    );
    antt_terms::with_large_stack(move |stack| {
    for found in FOUND {
    for found in FOUND {
    let far = format!("{}zero{}", "suc (".repeat(1000), ")".repeat(1000));
    let text = format!(
    }
    }
    })
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A blank that stands for a type is solved without a check of that type, where its formers say its universe.
/// The report on `u`, in which `{A : Type level}` is solved by `found`. To check `Big zero` is costly: the type of its argument takes 4,000 steps to compute.
];
const FOUND: [&str; 2] = [
fn another_universe_is_refused() {
fn report(found: &str, level: u32) -> DeclReport {
fn the_formers_say_the_universe() {
use antt_elab::session::{DeclReport, Status, check_file};
}
}
}
