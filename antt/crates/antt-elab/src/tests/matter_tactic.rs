




                "`rw` {NOWHERE}. {TAKES} 2; {IN_PARENTHESES}; or bind it with a typed `let x : T = rw … in …`"
                "`search` {NOWHERE}. An option ends its call: nothing after `depth 7` belongs to the call; if something after the options was meant for the call, write it before them, `search L depth 7`; or bind the call with a typed `let x : T = search depth 7 in …`"
                "`search` {NOWHERE}. {TAKES} 1; {IN_PARENTHESES}; or bind it with a typed `let x : T = search … in …`"
                "`search` {NOWHERE}; bind it with a typed `let x : T = search in …`; or, if you meant a set or a function of that name, bring it in by a `use` line"
                "code": "tactic-call-ended-by-an-option-has-no-goal",
                "longest": "L",
                "options": [{ "word": "depth", "number": 7 }],
                "tactic": bare("search"),
                "took": 0,
            "rw p zero",
            "rw p zero",
            "rw p",
            "rw p",
            "search depth 7",
            "search depth 7",
            "search p",
            "search p",
            "search",
            "search",
            "{call}"
            &at("rw p zero"),
            &at("rw p"),
            &at("search depth 7"),
            &at("search p"),
            &at("search"),
            ),
            ),
            ),
            ),
            *first_error(&text).expect("refused").words(),
            format!(
            format!(
            format!(
            format!(
            format!("`rw` {NOWHERE}; bind it with a typed `let x : T = rw … in …`"),
            format!("{NAT}{PATH}t : (p : Path ℕ zero zero) → ℕ\nt p = let y = {call} in zero\n");
            json!({
            json!({ "code": "tactic-that-could-take-fewer-has-no-goal", "tactic": bare("rw"), "took": 2, "shorter": "L" }),
            json!({ "code": "tactic-that-could-take-fewer-has-no-goal", "tactic": bare("search"), "took": 1, "shorter": "" }),
            json!({ "code": "tactic-that-could-take-more-has-no-goal", "tactic": bare("rw"), "took": 1 }),
            json!({ "code": "tactic-with-no-argument-has-no-goal", "tactic": bare("search") }),
            told,
            }),
        "A call takes the items after it for as long as it has a place for them: this one took";
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        assert_eq!(
        format!("{NAT}{PATH}t : (p : Path ℕ zero zero) → ℕ\nt p = let y = {call} in zero\n")
        let text =
    ] {
    ]);
    const IN_PARENTHESES: &str = "if an item after the call belongs to its list, put it inside the list's parentheses, as in `rw (f x, g) t` or `omega (h, f x)`";
    const NOWHERE: &str = "can only be checked against a known type, and nothing at this position supplies one (as the head of an application, or as the value of a `let` with no type, it has none)";
    const TAKES: &str =
    for (call, told) in [
    hold(&[
    let at = |call: &str| {
    }
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! another matter.)
//! every field is asserted, printed or not; and each text's words, whole: no old expression stands beside these findings any more, so these tests hold their words. (What a TACTIC refuses is
//! What the elaborator itself refuses of a tactic's call, as data: each row is a text, the text at the error's place, and the whole finding as the report writes it, so that
/// A call that is only ever checked, where nothing supplies a type: an untyped `let` asks its term for one. (None of `Prim`'s tactics has one way alone of being called under a goal: the fifth
/// finding, of a call at its full arity, is drawn by a plug-in's tactic in `tests/tactics.rs`.)
/// What each of those texts is told, whole: what was found, then `; `, then the advice.
fn a_call_that_has_no_goal() {
fn what_a_call_that_has_no_goal_is_told() {
use serde_json::json;
use super::matter_decl::{NAT, PATH, bare, first_error, hold};
}
}
