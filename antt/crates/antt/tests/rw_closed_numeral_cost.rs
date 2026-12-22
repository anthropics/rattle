


                .decls
                .find(|d| d.name == name)
                .iter()
                .unwrap_or_else(|| panic!("no declaration {name}: {:?}", checked.decls));
             constant at each layer of the closed numeral"
             each node of the tree that `tow m` unfolds to"
            "`big` took {big} elaboration steps (bound 11,400; 9,110 when set): rw's walk probably pays more than a \
            "`chain` took {chain} elaboration steps (bound 2,400; 1,891 when set)"
            "`lin` took {lin} elaboration steps (bound 5,000; 3,959 when set): rw's walk probably pays more than a constant at \
            .canonicalize()
            .expect("the fixture beside crates/");
            .join("../../fixtures/surface/accept/core/RewriteClosedNumeral.antt")
            assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
            big <= 11_400,
            chain <= 2_400,
            d.steps.elaboration
            let d = checked
            lin <= 5_000,
        );
        );
        );
        // measured when set: big 9,110, lin 3,959, chain 1,891
        assert!(
        assert!(
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let (big, lin, chain) = (steps("big"), steps("lin"), steps("chain"));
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
//! (docs/elaborator/s4 §4.13 "Where it looks"). `big` rewrites `zero` in a goal holding
//! `pow7`, 2⁷ `suc`s built by `double` and `◌+◌`: every layer computes, so the walk opens every layer, and its
//! Cost guard: `rw`'s walk over a CLOSED numeral that the goal computes to
//! cost must stay linear in the numeral. `lin` has a variable where `big` has `one`: it is opened to a tree of 2⁷
//! deterministic; the bounds are the measured figures with about a quarter of headroom, so a change
//! steps does not. Re-measure and restate when the walk changes on purpose.
//! stuck calls. `chain` opens twelve `where`-bound functions, each of which stands for the next. The counts are
//! that makes a layer cost more than a constant trips `big`'s bound and one that shifts a few hundred
fn rw_over_a_closed_numeral_costs_a_constant_for_each_layer() {
use std::path::Path;
}
