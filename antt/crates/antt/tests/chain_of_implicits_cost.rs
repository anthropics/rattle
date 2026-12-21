// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard for a chain: two chains that are equal and not one, `a(k+1) = a(k) → a(k)` and `b`
//! likewise, are compared in steps that grow with their length. With the typing context in the key of conversion's record they doubled
//! with each link: the codomains stand under a binder that the domains do not stand under.

use std::path::Path;

/// The elaboration and the kernel steps of `name`, admitted, in the fixture `accept/{fixture}.antt`.
fn steps_of(fixture: &'static str, name: &'static str) -> (u64, u64) {
    antt_terms::with_large_stack(move |stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../../fixtures/surface/accept/{fixture}.antt"))
            .canonicalize()
            .expect("the fixture beside crates/");
        let src = std::fs::read_to_string(&path).expect("readable");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let d = (checked.decls.iter())
            .find(|d| d.name == name)
            .unwrap_or_else(|| panic!("no declaration {name}: {:?}", checked.decls));
        assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
        (d.steps.elaboration, d.steps.kernel)
    })
}

/// The chain in a clause, its implicit arguments inferred: thirty links.
#[test]
fn a_chain_of_inferred_implicits_in_a_clause_is_checked_in_steps_that_grow_with_it() {
    let (e, k) = steps_of("clauses/AChainOfThirtyInferredImplicitsInAClause", "f");
    assert!(
        e <= 6_300 && k <= 8_900,
        "`f` took {e} elaboration and {k} kernel steps (bounds 6,300 and 8,900; 5,809 and 8,234 when set; the kernel once met the limit of 10,000,000)"
    );
}

/// The kernel's half, with no clause and no blank: `a(k+1) = a(k) → a(k)`, `b` likewise, and `refl : Id a30 b30`. Thirty links. The text
/// is made here and is no fixture: the reference checker reads every accepted surface fixture, remembers no comparison, and would meet
/// the thirty links in 2³⁰ contexts. It gives its own verdict on the shape at sixteen (`accept/core/TwoEqualChainsOfSixteenArrows`).
#[test]
fn two_equal_chains_of_arrows_are_found_equal_in_steps_that_grow_with_them() {
    let (e, k) = steps_of_two_chains(0);
    assert!(
        e <= 500 && k <= 550,
        "`same` took {e} elaboration and {k} kernel steps (bounds 500 and 550; 449 and 492 when set; the elaboration once met the limit of 10,000,000)"
