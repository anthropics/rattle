








                    && line.split(' ').nth(1).map(|n| n.trim_end_matches('.')) == Some(number)
                "docs/overview.md names primer §{number}, which is not there"
                line.starts_with('#')
                primer.lines().any(heading),
            "docs/overview.md names {path}, which is not there"
            );
            .as_array()
            .expect("a list")
            .expect("the last cell")
            .filter_map(|w| w.as_str())
            .iter()
            .map(str::to_owned)
            .next()
            .nth(1)
            .rsplit('|')
            .skip(1)
            .split('"')
            .split('§')
            .trim_start_matches('"')
            assert!(
            let heading = |line: &str| {
            let number = number.trim().trim_end_matches(',');
            root().join(path).exists(),
            };
        "crates/antt-elab/src/elab/forms/mod.rs",
        "docs/overview.md, \"What AnTT has\", does not name {missing:?}: say there what each is for"
        "pub(crate) fn prim()",
        );
        .and_then(|t| t.split("\n}").next());
        .collect();
        .collect();
        .expect("its end")
        .expect("the heading");
        .filter(|name| !quoted(&page).any(|q| q.split(' ').any(|w| w == name.as_str())))
        .flat_map(listed)
        .flat_map(|r| r.split("\n        (\""));
        .into_iter()
        .map(str::to_owned)
        .next()
        .split("\n    (")
        .split("\n]")
        .split_once("\n## What AnTT has\n")
        assert!(
        for number in row
        missing.is_empty(),
        row.trim_start()
        serde_json::from_str(&read("tools/words/words.json")).expect("JSON");
        words[key]
        {
        }
    );
    );
    assert!(
    assert!(tactics.contains(&"grind".to_owned()) && commands.contains(&"check".to_owned()));
    for path in quoted(&page).filter(is_path) {
    for row in features().lines().filter(|row| row.contains("| primer §")) {
    let (_, rest) = page
    let (_, table) = text.split_once(from).expect("the table");
    let commands = first_strings("crates/antt-cli/src/lib.rs", "const COMMANDS:");
    let first = |row: &str| {
    let is_path = |q: &&str| q.contains('/') && q.is_ascii() && !q.contains([' ', '*']);
    let listed = |key: &str| {
    let missing: Vec<_> = (names.iter())
    let mut names: Vec<String> = ["keywords", "sorts", "marks"]
    let page = features();
    let page = read("docs/overview.md");
    let page = read("docs/overview.md");
    let primer = read("docs/primer.md");
    let rows = table
    let table = table
    let tactics = first_strings(
    let text = read(file);
    let words: serde_json::Value =
    names.extend(tactics.into_iter().chain(commands));
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    rest.split("\n## ").next().expect("the section").to_owned()
    rows.skip(1).filter_map(first).collect()
    std::fs::read_to_string(root().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
    text.split('`').skip(1).step_by(2)
    }
    }
    };
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `docs/overview.md` says what antt has today. Held here: it names every keyword, mark, tactic and command, and each file and primer section that it points to exists.
/// The first string of each row of the table that begins at `from` in `file`.
/// The page from "What AnTT has" to the next heading.
/// What stands between backticks.
fn features() -> String {
fn first_strings(file: &str, from: &str) -> Vec<String> {
fn quoted(text: &str) -> impl Iterator<Item = &str> {
fn read(path: &str) -> String {
fn root() -> PathBuf {
fn the_page_names_every_word_tactic_and_command() {
fn what_the_page_points_to_exists() {
use std::path::{Path, PathBuf};
}
}
}
}
}
}
}
