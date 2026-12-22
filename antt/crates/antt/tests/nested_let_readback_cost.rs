


             nested-`let` body back instead of comparing the shared values (matches_sem/oracle.rs `state`)"
            "`f` took {steps} elaboration steps (bound 20,000; 4,072 when set): matches §13's check is probably reading the \
            .canonicalize()
            .decls
            .expect("the fixture beside crates/");
            .find(|d| d.name == "f")
            .iter()
            .join("../../fixtures/surface/accept/clauses/NestedSharedLets.antt")
            .unwrap_or_else(|| panic!("no declaration f: {:?}", checked.decls));
            steps <= 20_000,
        );
        // measured: 4,072 (the body is elaborated twice)
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
        eprintln!("`f`: {steps} elaboration steps");
        let checked = antt_elab::session::check_path(&path, &src, opts);
        let d = checked
        let opts = antt_elab::session::CheckOptions::on(stack);
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        let src = std::fs::read_to_string(&path).expect("readable");
        let steps = d.steps.elaboration;
    antt_terms::with_large_stack(|stack| {
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (past 10 M steps). The check compares the two
//! Cost guard: matches §13's check on a clause body of nested shared `let`s. A value keeps a `let`'s sharing and its read-back
//! does not: the fixture's twenty-two nested `let`s of pairs, each used four times, read back exponentially
//! read-back of the body, nor for the record to stop listening early in the task.
//! sides as VALUES, the kernel's record of decided judgments keeping the comparison to the distinct pairs.
//! The count is deterministic; the bound leaves room for the comparison to change but not for a
fn nested_shared_lets_are_checked_without_an_exponential_readback() {
use std::path::Path;
}
