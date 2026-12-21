// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `docs/overview.md` says what antt has today. Held here: it names every keyword, mark, tactic and command, and each file and primer section that it points to exists.

use std::path::{Path, PathBuf};

fn read(path: &str) -> String {
    std::fs::read_to_string(root().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The page from "What AnTT has" to the next heading.
fn features() -> String {
    let page = read("docs/overview.md");
    let (_, rest) = page
        .split_once("\n## What AnTT has\n")
        .expect("the heading");
    rest.split("\n## ").next().expect("the section").to_owned()
}

/// What stands between backticks.
fn quoted(text: &str) -> impl Iterator<Item = &str> {
    text.split('`').skip(1).step_by(2)
}

/// The first string of each row of the table that begins at `from` in `file`.
fn first_strings(file: &str, from: &str) -> Vec<String> {
    let text = read(file);
    let (_, table) = text.split_once(from).expect("the table");
    let table = table
        .split("\n]")
        .next()
        .and_then(|t| t.split("\n}").next());
    let rows = table
        .expect("its end")
        .split("\n    (")
        .flat_map(|r| r.split("\n        (\""));
    let first = |row: &str| {
        row.trim_start()
            .trim_start_matches('"')
            .split('"')
            .next()
            .map(str::to_owned)
    };
    rows.skip(1).filter_map(first).collect()
}

#[test]
fn the_page_names_every_word_tactic_and_command() {
    let words: serde_json::Value =
        serde_json::from_str(&read("tools/words/words.json")).expect("JSON");
    let listed = |key: &str| {
        words[key]
            .as_array()
