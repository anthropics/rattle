







                        in_headers.insert((id.to_string(), name.clone()));
                        in_table.insert((id.to_string(), format!("{tree}/{name}")));
                    continue;
                    failures.push(format!("at {}: no fixture {tree}/{name}", cells[1]));
                    failures.push(format!("{name}: its twin {twin} is no fixture"));
                    for id in cells[1].split(", ") {
                    for id in ids.split(", ") {
                    }
                    }
                .and_then(|l| l.strip_prefix("-- theory: "))
                .lines()
                .nth(1)
                continue;
                if !fixtures.join(format!("{tree}/{name}.core.antt")).is_file() {
                if !fixtures.join(twin).is_file() {
                if cells[1] == "rows" {
                if name.starts_with("theory/") {
                let twin = twin.split(';').next().unwrap().trim();
                None => failures.push(format!("{name}: line 2 is not `-- theory: <rows>`")),
                Some(ids) => {
                }
                }
                }
                }
                }
            "the table lists {name} at {id}: its `-- theory:` line does not name that row"
            "{name} says that it holds {id}: the table does not list it there"
            // A fixture's name stands between backticks. (The head's cells name the two trees.)
            continue;
            failures.push(format!("this row has not four cells: {line}"));
            for name in cell.split('`').skip(1).step_by(2) {
            for twin in text.lines().filter_map(|l| l.strip_prefix("-- twin: ")) {
            let file = path.file_name().unwrap().to_str().unwrap();
            let name = format!("{tree}/theory/{name}");
            let path = entry.unwrap().path();
            let Some(name) = file.strip_suffix(".core.antt") else {
            let text = fs::read_to_string(&path).unwrap();
            match text
            {
            }
            }
            }
            };
        "docs/kernel/theory-index.md, \"Fixtures by row\", against fixtures/: {} failure(s):\n{}",
        ));
        ));
        .expect("theory-index.md has no section \"Fixtures by row\"");
        .split_once("\n## Fixtures by row")
        // No cell holds a bar: inside a cell the theory's files write U+2223.
        failures.is_empty(),
        failures.join("\n")
        failures.len(),
        failures.push(format!(
        failures.push(format!(
        for (cell, tree) in [(cells[2], "accept"), (cells[3], "reject")] {
        for entry in fs::read_dir(fixtures.join(tree).join("theory")).unwrap() {
        if cells.len() != 6 {
        let cells: Vec<&str> = line.split('|').map(str::trim).collect();
        }
        }
        }
    );
    // What the fixtures' own headers say.
    // What the table says of the area `theory`: (row id, "accept/theory/Name").
    assert!(
    assert!(!in_headers.is_empty(), "no fixture under fixtures/*/theory");
    for (id, name) in in_headers.difference(&in_table) {
    for (id, name) in in_table.difference(&in_headers) {
    for line in section.lines().filter(|l| l.starts_with("| ")) {
    for tree in ["accept", "reject"] {
    let (_, rest) = index
    let fixtures = antt_root().join("fixtures");
    let index = fs::read_to_string(antt_root().join("docs/kernel/theory-index.md")).unwrap();
    let mut failures = Vec::new();
    let mut in_headers = BTreeSet::new();
    let mut in_table = BTreeSet::new();
    let section = rest.split("\n## ").next().unwrap();
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    }
    }
    }
    }
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!   (`-- theory: G1, M5`). It stands in the table at each of those rows and at no other.
//! - A `-- twin:` line names a fixture that exists.
//! - Every fixture named in the table exists, in the tree (accept or reject) of its column.
//! - Every fixture of the area `theory` says on its second line which rows it holds
//! `docs/kernel/theory-index.md`, section "Fixtures by row", is held to the fixtures that it names.
//! follows. Whether a fixture does hold the row it names is for its reader: no program checks that.
//! So a fixture that is renamed, moved or given another row turns this test red until the table
fn antt_root() -> PathBuf {
fn the_table_by_row_and_the_fixtures_agree() {
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
}
}
