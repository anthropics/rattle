




                "`{name}` took {elaboration} elaboration steps and {kernel} kernel steps (bound 100,000 for each): a chain of `let`s was probably written out as a tree"
                elaboration <= 100_000 && kernel <= 100_000,
                let renamed = line.replace(&before, "BEFORE").replace(&last, &name(k));
                text.push('\n');
                text.push_str(&renamed.replace("BEFORE", &name(k - 1)));
            );
            .canonicalize()
            .expect("the fixture beside crates/");
            .join("../../fixtures/surface/accept/clauses/WhatTheAuthorWroteKeepsItsLets.antt")
            // (2²⁴ is some 16 million)
            assert!(
            assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
            eprintln!("`{name}`: {elaboration} elaboration steps, {kernel} kernel steps");
            for k in IN_THE_FIXTURE..=HERE {
            let (name, elaboration, kernel) = (&d.name, d.steps.elaboration, d.steps.kernel);
            text.push('\n');
            text.push_str(&line.replace(&last, &name(HERE)));
            }
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(checked.decls.len(), 14, "four data types and ten functions");
        for d in &checked.decls {
        if line.starts_with(&format!("  let {last} :")) {
        let checked = antt_elab::session::check_path(&path, &src, opts);
        let opts = antt_elab::session::CheckOptions::on(stack);
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        let src = longer(&std::fs::read_to_string(&path).expect("readable"));
        }
        }
        } else {
    antt_terms::with_large_stack(|stack| {
    for line in fixture.lines() {
    let (last, before) = (name(IN_THE_FIXTURE), name(IN_THE_FIXTURE - 1));
    let mut text = String::new();
    let name = |k: usize| format!("a{k}");
    text
    }
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Cost guard: a scrutinee, a motive and an argument of a recursive call that name a chain of `let`s, each used twice. The compiler of matches puts what the author wrote into its term as it was
//! elaborated, and writes the value of a `let` around the match as the `let`'s variable. Read back as a tree, each text doubles with each `let`.
//! The text at twenty-four `let`s is made here from the fixture's, which has ten: a program that sweeps the fixtures may read a text as a tree.
/// The fixture's text with each chain of `let`s continued to [`HERE`].
const HERE: usize = 24;
const IN_THE_FIXTURE: usize = 10;
fn a_chain_of_lets_is_not_written_out_by_the_compiler_of_matches() {
fn longer(fixture: &str) -> String {
use std::path::Path;
}
}
