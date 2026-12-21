// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a scrutinee, a motive and an argument of a recursive call that name a chain of `let`s, each used twice. The compiler of matches puts what the author wrote into its term as it was
//! elaborated, and writes the value of a `let` around the match as the `let`'s variable. Read back as a tree, each text doubles with each `let`.
//!
//! The text at twenty-four `let`s is made here from the fixture's, which has ten: a program that sweeps the fixtures may read a text as a tree.

use std::path::Path;

const IN_THE_FIXTURE: usize = 10;
const HERE: usize = 24;

/// The fixture's text with each chain of `let`s continued to [`HERE`].
fn longer(fixture: &str) -> String {
    let name = |k: usize| format!("a{k}");
    let (last, before) = (name(IN_THE_FIXTURE), name(IN_THE_FIXTURE - 1));
    let mut text = String::new();
    for line in fixture.lines() {
        if line.starts_with(&format!("  let {last} :")) {
            for k in IN_THE_FIXTURE..=HERE {
                let renamed = line.replace(&before, "BEFORE").replace(&last, &name(k));
                text.push_str(&renamed.replace("BEFORE", &name(k - 1)));
                text.push('\n');
            }
        } else {
            text.push_str(&line.replace(&last, &name(HERE)));
            text.push('\n');
        }
