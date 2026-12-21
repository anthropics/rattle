



            "  let e{k} : ℕ = elim x [ zero ↦ zero | suc zero ↦ zero | suc (suc m) ↦ m ] in\n"
        "{few} steps after 64 lets, {many} after 4,096"
        );
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        let c = check_file(&text, stack);
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        many <= 2 * few,
        String::from("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nt : ℕ → ℕ\nt x =\n");
        t.steps.elaboration + t.steps.kernel
        text += &format!(
        text += &format!("  let a{k} : ℕ = x in\n");
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    for k in 0..elims {
    for k in 0..lets {
    let (few, many) = (more(64), more(4096));
    let more = |lets| steps(64, lets) - steps(0, lets);
    let mut text =
    text += "  x\n";
    }
    }
    })
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An `elim` expression that is not flat has its cases checked, each closed over what it names of the context (docs/elaborator/matches, 13.11). It does not pay for the rest.
/// The steps, the kernel's among them, of `elims` such expressions, written after `lets` other `let`s.
fn steps(elims: usize, lets: usize) -> u64 {
fn the_check_of_an_elim_stops_at_the_entries_that_it_keeps() {
use antt_elab::session::{Status, check_file};
}
}
