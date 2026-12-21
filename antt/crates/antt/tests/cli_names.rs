// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the command prints about a core file or an artifact whose names hold what no line may hold
//! (docs/listing.md, "Names"): a name ends no line and no field, and what is printed reads back.

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};

/// A directory of this test's own, with the file `F.core.antt` in it.
fn with_file(test: &str, text: &str) -> PathBuf {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-cli-names-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a directory");
    common::write(dir.join("F.core.antt"), text).expect("a file");
    dir
}

fn antt(dir: &PathBuf, args: &[&str]) -> Output {
    let mut c = Command::new(common::antt_program());
    c.current_dir(dir).args(args).output().expect("antt runs")
}

/// `odd` is a line end, a forged row of `--timings`, a tab and a forged verdict; `uses` reads it.
const TEXT: &str = "\"a\\u{a}evil\\u{9}def\\u{9}1\\u{9}1\\u{9}0\\u{9}0\\u{9}\\u{9}\\u{9}0\\u{9}\\u{a}rejected [Parse]\" : Type 1
\"a\\u{a}evil\\u{9}def\\u{9}1\\u{9}1\\u{9}0\\u{9}0\\u{9}\\u{9}\\u{9}0\\u{9}\\u{a}rejected [Parse]\" = Type 0

uses : Type 1
uses = \"a\\u{a}evil\\u{9}def\\u{9}1\\u{9}1\\u{9}0\\u{9}0\\u{9}\\u{9}\\u{9}0\\u{9}\\u{a}rejected [Parse]\"
";

#[test]
fn a_row_of_timings_is_one_line_of_ten_fields() {
    let dir = with_file("timings", TEXT);
    let out = antt(&dir, &["check", "--timings", "F.core.antt"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let rows = String::from_utf8(out.stdout).expect("text");
    // (the header, and a row for each of the two definitions)
    assert_eq!(rows.lines().count(), 3, "{rows}");
    assert!(
        rows.lines().all(|row| row.split('\t').count() == 10),
        "{rows}"
    );
    let stated = "a\\u{a}evil\\u{9}def";
