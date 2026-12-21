// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: `rw`'s walk over a CLOSED numeral that the goal computes to
//! (docs/elaborator/s4 §4.13 "Where it looks"). `big` rewrites `zero` in a goal holding
//! `pow7`, 2⁷ `suc`s built by `double` and `◌+◌`: every layer computes, so the walk opens every layer, and its
//! cost must stay linear in the numeral. `lin` has a variable where `big` has `one`: it is opened to a tree of 2⁷
//! stuck calls. `chain` opens twelve `where`-bound functions, each of which stands for the next. The counts are
//! deterministic; the bounds are the measured figures with about a quarter of headroom, so a change
//! that makes a layer cost more than a constant trips `big`'s bound and one that shifts a few hundred
//! steps does not. Re-measure and restate when the walk changes on purpose.

use std::path::Path;

#[test]
fn rw_over_a_closed_numeral_costs_a_constant_for_each_layer() {
    antt_terms::with_large_stack(|stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures/surface/accept/core/RewriteClosedNumeral.antt")
            .canonicalize()
            .expect("the fixture beside crates/");
        let src = std::fs::read_to_string(&path).expect("readable");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let steps = |name: &str| {
