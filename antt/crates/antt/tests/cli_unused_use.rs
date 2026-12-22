











                    "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n{fields}{definitions}"
                "Above.antt",
                "App.antt",
                "App.antt",
                "App.antt",
                "from lib.App use t\n\npub s : Type 1\ns = Type 0\n",
                "from lib.Low use a, b\n\npub m : Type 1\nm = a\n",
                "from lib.Low use a, b\nuse lib.Mid\nfrom lib.Mid use m as n\nuse lib.Low as L\n\npub y : Type 1\ny = Type 0\n",
                "from lib.Mid use m\nfrom lib.Low use a as other\n\npub t : Type 1\nt = m\n",
                "Lib.antt",
                "Low.antt",
                "Many.antt",
                "Mid.antt",
                "pub a : Type 1\na = Type 0\n\npub b : Type 1\nb = Type 0\n",
                "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub f : U\n\npub f : Type 1\nf = Type 0\n",
                "pub mod Low\npub mod Mid\npub mod App\npub mod Many\n",
                "R.antt",
                "R.antt",
                "use lib.R\nfrom lib.R use R\n\npub t : R → R.U\nt = R.f10\n",
                "use lib.R\nfrom lib.R use R\n\npub t : R → R.U\nt = R.f\n",
                &format!(
                ),
                Some(0),
                vec![of_app.clone(), of_many.clone(), of_mid.clone()]
            "{args:?}"
            "{args:?}"
            "{run}"
            "{run}: {line}"
            &covered["kind"],
            &covered["module"],
            &covered["names"]
            &covered["spelling"],
            &serde_json::json!("CoveredName"),
            &serde_json::json!("lib.R"),
            &serde_json::json!("R"),
            &serde_json::json!(["f"])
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
            (
            ("antt-project.json", r#"{"name": "lib", "src": "."}"#),
            ("antt-project.json", r#"{"name": "lib", "src": "."}"#),
            ("antt-project.json", r#"{"name": "lib", "src": "."}"#),
            ("Lib.antt", "pub mod R\npub mod App\n"),
            ("Lib.antt", "pub mod R\npub mod App\npub mod Above\n"),
            (exit, warnings),
            (Some(0), vec![of_app.clone()]),
            (Some(0), vec![of_app.to_string()]),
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
            ),
            .args(["report", file])
            .args(args)
            .collect();
            .concat();
            .contains(":2:18: warning: nothing in this file uses `a as a1`, `b as b1`: take")
            .current_dir(&dir.0)
            .current_dir(&self.0)
            .env("ANTT_CACHE_DIR", dir.0.join("cache"))
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .expect("antt runs");
            .expect("antt runs");
            .map(|bytes| String::from_utf8_lossy(bytes))
            .map(|line| line.trim_start_matches("./").to_string())
            .output()
            .output()
            dir.warnings(args),
            dir.warnings(args),
            let path = dir.join(file);
            line.starts_with(begins) && !line.contains("f13") && line.len() < 500,
            panic!("{run}: {warnings:?}")
            std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
            std::fs::write(path, text).expect("written");
        "covered",
        "covered-many",
        "leaf",
        "{app}"
        "{report}"
        "{warnings:?}"
        &[
        &[
        &[
        &["check", "--no-cache", "App.antt"],
        &["check", "--no-cache", "App.antt"],
        &["check", "."],
        &["check", "."][..],
        &["check", "App.antt"],
        &["check", "App.antt"][..],
        (
        (
        ("antt-project.json", r#"{"name": "lib", "src": "."}"#),
        ("App.antt", &(lines + "\nx : Type 1\nx = b0\n")),
        ("Lib.antt", "pub mod Low\npub mod App\n"),
        ("Low.antt", low),
        (exit, leaves),
        (out.status.code(), warnings)
        (Some(0), vec!["a", "b", "lib.Mid", "m as n", "lib.Low as L"]),
        ),
        ),
        );
        );
        );
        );
        .args(["report", "--no-cache", "App.antt"])
        .collect();
        .collect();
        .current_dir(&dir.0)
        .expect("antt runs");
        .filter_map(|line| line.split('`').nth(1))
        .find(|m| m["name"] == "lib.App")
        .map(|f| format!("\npub {f} : Type 1\n{f} = Type 0\n"))
        .output()
        .unwrap_or_else(|| panic!("{above}"));
        ],
        ],
        ],
        app["header_warnings"][0]["names"],
        assert!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(exit, Some(0), "{run}");
        Dir(dir)
        for (file, text) in files {
        let (exit, mut warnings) = dir.warnings(&["check", "."]);
        let (exit, warnings) = dir.warnings(&["check", "App.antt"]);
        let [line] = &warnings[..] else {
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let dir = std::env::temp_dir().join(format!("antt-unused-{tag}-{}", std::process::id()));
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let printed = [&out.stdout, &out.stderr]
        let warnings = (printed.lines().filter(|line| line.contains("warning")))
        report("App.antt")["header_warnings"][0]["names"],
        serde_json::from_slice(&out.stdout).expect("a report")
        serde_json::json!(names)
        serde_json::json!(names),
        String::from_iter((0..12).map(|k| format!("from lib.Low use a as a{k}, b as b{k}\n")));
        warnings.sort();
        warnings[1]
        }
        };
    "is brought in here and nothing in this file uses it: take it off the `use` line";
    );
    );
    );
    );
    );
    );
    );
    );
    // (a file with more than one gets one line in a folder's check, at the first)
    // (and a line for each leaf)
    // a file: its own, and not those of what it imports
    // the folder: each module's, from nothing and then out of the checked files
    /// `antt` run in the folder over a cache in it: the exit code, and the lines that it printed which hold `warning`.
    ] {
    ] {
    ];
    assert!(
    assert!(warnings[0].ends_with(&format!("`a as a0` {SAID}")));
    assert!(warnings[10].contains(":11:18: warning: nothing in this file uses 4 more"));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((exit, warnings.len()), (Some(0), 11), "{warnings:?}");
    fn drop(&mut self) {
    fn new(tag: &str, files: &[(&str, &str)]) -> Dir {
    fn warnings(&self, args: &[&str]) -> (Option<i32>, Vec<String>) {
    for args in [
    for args in [
    for run in ["from nothing", "over the cache"] {
    for run in ["from nothing", "over the cache"] {
    let (exit, warnings) = dir.warnings(&["check", "Many.antt"]);
    let (exit, warnings) = Dir::new("lines", &files).warnings(&["check", "App.antt"]);
    let above = report("Above.antt");
    let app = (above["modules"].as_array().expect("modules").iter())
    let begins = "App.antt:2:16: warning: `R.f10`, `R.f11`, `R.f12` and 37 more (";
    let covered = &report["header_warnings"][0];
    let definitions: String = (names.iter())
    let dir = Dir::new(
    let dir = Dir::new(
    let dir = Dir::new(
    let fields: String = names.iter().map(|f| format!("  pub {f} : U\n")).collect();
    let files = [
    let leaves: Vec<&str> = (warnings.iter())
    let lines =
    let low = "pub a : Type 1\na = Type 0\n\npub b : Type 1\nb = Type 0\n";
    let names: Vec<String> = (10..50).map(|k| format!("f{k}")).collect();
    let of_app = "App.antt:2:16: warning: `R.f` means the member of `R`, not the name of the module `lib.R`, which is brought in as `R` too: for that, write `package.lib.R.f`, or bring the module in `as` another name";
    let of_app = format!("App.antt:2:18: warning: `a as other` {SAID}");
    let of_many = "Many.antt:1:18: warning: 5 names that this file's `use` lines bring in are used by nothing in it: `a`, `b`, `lib.Mid` and 2 more: take them off those lines (`antt check Many.antt` says where)".to_string();
    let of_mid = format!("Mid.antt:1:21: warning: `b` {SAID}");
    let out = Command::new(common::antt_program())
    let report = |file: &str| -> serde_json::Value {
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
    }
    }
    }
    }
    }
    }
    }
    };
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The warnings on a header's `use` lines, through the program `antt`: of a leaf that nothing uses, and of a name that a member covers.
//! Their words and places, for whom they are printed, that a check over the cache repeats them, and that they move no exit status.
/// A project's folder, removed on drop.
/// and for a module that it imports.
/// no exit status, and `antt report` has it as data.
/// Past five leaves a file is told by lines, and past ten lines by a count.
/// The warning of a name that a member covers: its words and place, from nothing and out of the checked file, for a folder and for a file; it moves
/// Where many names are covered, the printed line shows three and counts the others, cold and out of the checked file. `antt report` has every name, for the file
const SAID: &str =
fn a_covered_name_is_warned_of_and_refuses_nothing() {
fn a_long_list_of_covered_names_is_cut_in_the_line_and_whole_in_the_report() {
fn an_unused_leaf_is_warned_of_and_refuses_nothing() {
fn many_unused_leaves_are_told_by_lines() {
impl Dir {
impl Drop for Dir {
mod common;
struct Dir(PathBuf);
use std::path::PathBuf;
use std::process::Command;
}
}
}
}
}
}
