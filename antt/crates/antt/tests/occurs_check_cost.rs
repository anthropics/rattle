


                .decls
                .find(|d| d.name == name)
                .iter()
                .unwrap_or_else(|| panic!("no declaration {name}: {:?}", checked.decls));
             again (matches §7.9's solution step)"
             {light}): matches §7.9's occurs check is probably reading the solved index back fully unfolded \
            "`hdHeavy` took {heavy} elaboration steps (bound 105,000; 87,100 when set; `hdLight` takes \
            "`hdLight` took {light} elaboration steps (bound 100,000; 82,563 when set)"
            .canonicalize()
            .expect("the fixture beside crates/");
            .join("../../fixtures/surface/accept/clauses/OccursCheckFoldedFirst.antt")
            assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
            d.steps.elaboration
            heavy <= 105_000,
            let d = checked
            light <= 100_000,
        );
        );
        // measured when set: hdLight 82,563, hdHeavy 87,100 (4,806,910 reading back unfolded)
        assert!(
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let (light, heavy) = (steps("hdLight"), steps("hdHeavy"));
        let checked = antt_elab::session::check_path(&path, &src, opts);
        let opts = antt_elab::session::CheckOptions::on(stack);
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        let src = std::fs::read_to_string(&path).expect("readable");
        let steps = |name: &str| {
        };
    antt_terms::with_large_stack(|stack| {
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! are deterministic; the bounds are the measured figures with about a fifth of headroom, so a
//! change that reads solutions back unfolded again trips `hdHeavy`'s and one that shifts a few
//! Cost guard: matches §7.9's occurs check on a solved index reads it back FOLDED first and unfolds
//! costs what `hdLight` — the same program over a constant index function — does. The counts
//! each of sixteen branches: read back fully unfolded, its
//! four solutions cost 4.8 M elaboration steps (linear in that normal form); folded, `hdHeavy`
//! matches §7.9, the solution step's as-built note). `hdHeavy` matches `rcons` at indices
//! only to confirm an occurrence the folded form reports (clauses/lower/unify.rs `occurs`;
//! purpose.
//! that compute to `ucons (heavy x) …`, where `heavy x`'s normal form is a tree of 2¹² leaves in
//! thousand steps does not. Re-measure and restate when the clause compiler's terms change on
fn the_occurs_check_reads_a_solved_index_back_unfolded_only_to_confirm_an_occurrence() {
use std::path::Path;
}
