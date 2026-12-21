// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `docs/kernel/theory-index.md`, section "Fixtures by row", is held to the fixtures that it names.
//!
//! - Every fixture named in the table exists, in the tree (accept or reject) of its column.
//! - Every fixture of the area `theory` says on its second line which rows it holds
//!   (`-- theory: G1, M5`). It stands in the table at each of those rows and at no other.
//! - A `-- twin:` line names a fixture that exists.
//!
//! So a fixture that is renamed, moved or given another row turns this test red until the table
//! follows. Whether a fixture does hold the row it names is for its reader: no program checks that.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

fn antt_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

#[test]
fn the_table_by_row_and_the_fixtures_agree() {
    let fixtures = antt_root().join("fixtures");
    let index = fs::read_to_string(antt_root().join("docs/kernel/theory-index.md")).unwrap();
    let (_, rest) = index
        .split_once("\n## Fixtures by row")
        .expect("theory-index.md has no section \"Fixtures by row\"");
    let section = rest.split("\n## ").next().unwrap();
    let mut failures = Vec::new();

    // What the table says of the area `theory`: (row id, "accept/theory/Name").
    let mut in_table = BTreeSet::new();
    for line in section.lines().filter(|l| l.starts_with("| ")) {
        // No cell holds a bar: inside a cell the theory's files write U+2223.
        let cells: Vec<&str> = line.split('|').map(str::trim).collect();
        if cells.len() != 6 {
            failures.push(format!("this row has not four cells: {line}"));
            continue;
        }
        for (cell, tree) in [(cells[2], "accept"), (cells[3], "reject")] {
            // A fixture's name stands between backticks. (The head's cells name the two trees.)
            for name in cell.split('`').skip(1).step_by(2) {
                if cells[1] == "rows" {
                    continue;
                }
                if !fixtures.join(format!("{tree}/{name}.core.antt")).is_file() {
                    failures.push(format!("at {}: no fixture {tree}/{name}", cells[1]));
                }
                if name.starts_with("theory/") {
                    for id in cells[1].split(", ") {
                        in_table.insert((id.to_string(), format!("{tree}/{name}")));
                    }
                }
            }
