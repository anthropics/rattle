// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the elaborator itself refuses of a tactic's call, as data: each row is a text, the text at the error's place, and the whole finding as the report writes it, so that
//! every field is asserted, printed or not; and each text's words, whole: no old expression stands beside these findings any more, so these tests hold their words. (What a TACTIC refuses is
//! another matter.)

use serde_json::json;

use super::matter_decl::{NAT, PATH, bare, first_error, hold};

/// A call that is only ever checked, where nothing supplies a type: an untyped `let` asks its term for one. (None of `Prim`'s tactics has one way alone of being called under a goal: the fifth
/// finding, of a call at its full arity, is drawn by a plug-in's tactic in `tests/tactics.rs`.)
#[test]
fn a_call_that_has_no_goal() {
    let at = |call: &str| {
        format!("{NAT}{PATH}t : (p : Path ℕ zero zero) → ℕ\nt p = let y = {call} in zero\n")
    };
    hold(&[
        (
            &at("search depth 7"),
            "search depth 7",
            json!({
                "code": "tactic-call-ended-by-an-option-has-no-goal",
                "tactic": bare("search"),
                "options": [{ "word": "depth", "number": 7 }],
                "took": 0,
                "longest": "L",
            }),
        ),
        (
            &at("search"),
            "search",
            json!({ "code": "tactic-with-no-argument-has-no-goal", "tactic": bare("search") }),
        ),
        (
            &at("search p"),
            "search p",
            json!({ "code": "tactic-that-could-take-fewer-has-no-goal", "tactic": bare("search"), "took": 1, "shorter": "" }),
        ),
        (
            &at("rw p"),
            "rw p",
            json!({ "code": "tactic-that-could-take-more-has-no-goal", "tactic": bare("rw"), "took": 1 }),
        ),
        (
            &at("rw p zero"),
            "rw p zero",
            json!({ "code": "tactic-that-could-take-fewer-has-no-goal", "tactic": bare("rw"), "took": 2, "shorter": "L" }),
        ),
