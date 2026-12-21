// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checked file in part (docs/packaging.md §4.3a) under the command itself: a project with one failing proof, checked run after run over one cache directory. The
//! planted cases are in antt-elab's own `tests/standing/in_part.rs`. Here: that what the command PRINTS and COUNTS of a module which it takes from such a file is what it prints and counts where it
//! elaborates the module; that `antt report` tells such a file apart; that threads change nothing; and that the check of one file, and a print, go over such files as over no cache.

mod common;

use serde_json::Value;
use std::process::Command;

/// A project of one library `l` in a folder of its own, with cache directories in it, removed on drop.
struct Project(std::path::PathBuf);

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// What a run of the command gave: the exit status, stdout, and stderr without the seconds.
type Said = (Option<i32>, String, String);

impl Project {
    fn new(tag: &str, files: &[(&str, &str)]) -> Project {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-in-part-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        let project = r#"{"name": "l"}"#;
        std::fs::write(dir.join("antt-project.json"), project).expect("a file");
        let p = Project(dir);
        let mods: String = (files.iter())
            .map(|(name, _)| format!("pub mod {name}\n"))
            .collect();
        p.write("Lib", &mods);
        for (name, text) in files {
            p.write(name, text);
        }
        p
    }

    fn write(&self, module: &str, text: &str) {
        std::fs::write(self.0.join(format!("src/{module}.antt")), text).expect("a file");
    }

    /// `antt ARGS` in the project's folder, over its cache directory `cache`; with none, `--no-cache`.
    fn antt(&self, cache: Option<&str>, args: &[&str]) -> Said {
        let mut c = Command::new(common::antt_program());
        c.args(args)
            .current_dir(&self.0)
            .env_remove("ANTT_CACHE_DEBUG");
        match cache {
            Some(dir) => c.env("ANTT_CACHE_DIR", self.0.join(dir)),
            None => c.arg("--no-cache"),
        };
        let out = c.output().expect("antt runs");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        let timeless = (text(&out.stderr).lines())
            .map(|l| l.rsplit_once(", in ").map_or(l, |(before, _)| before))
            .collect::<Vec<_>>()
            .join("\n");
        (out.status.code(), text(&out.stdout), timeless)
    }

    /// The document of `antt report . -j 1`.
    fn report(&self, cache: Option<&str>) -> Value {
        let (_, stdout, stderr) = self.antt(cache, &["report", ".", "-j", "1"]);
        serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("no JSON ({e}):\n{stdout}\n{stderr}"))
    }
}

const FAILS: &str = "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : Type 0\nbad = Type 0\n\nabbrev pub worse : Type 1\nworse = bad\n";
const MENDED: &str = "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : Type 1\nbad = Type 0\n\nabbrev pub worse : Type 1\nworse = bad\n";

/// One module with a failing proof; modules that use what is admitted of it, that wait for the proof, that wait for one that waits, and that stand whole above one that waits; and one by itself.
const LOOP: [(&str, &str); 7] = [
    ("A", FAILS),
    (
        "Q",
        "from l.A use good\n\nabbrev pub q : Type 1\nq = good\n",
    ),
    (
        "S",
        "from l.A use good, bad\n\nabbrev pub fine : Type 1\nfine = good\n\nabbrev pub waits : Type 1\nwaits = bad\n",
    ),
    (
        "S1",
        "from l.A use good, bad\n\nabbrev pub x : Type 1\nx = good\n\nabbrev pub y : Type 1\ny = bad\n\nabbrev pub z : Type 1\nz = y\n",
    ),
    (
        "K",
        "from l.S use fine\n\nabbrev pub k : Type 1\nk = fine\n",
    ),
    (
        "K2",
        "from l.S use waits\n\nabbrev pub further : Type 1\nfurther = waits\n",
    ),
    ("D", "pub data U : Type 0 where\n  u : U\n"),
];

/// What the library's summary line counts: its modules, the declarations admitted and not, the modules with errors, and of these those that only wait for other modules.
fn counts(stderr: &str) -> (usize, usize, usize, usize, usize) {
    let sums = common::lib_summary(stderr, "l");
    (
        sums.modules,
        sums.admitted,
        sums.rejected,
        common::summary_num(stderr, " with errors"),
        common::summary_num(stderr, " with no error of their own"),
    )
}

const CHECK: [&str; 4] = ["check", ".", "-j", "1"];

/// What `antt check DIR` prints of the declarations that were not admitted, its exit status and the sums of its last line are the same in every run: over no cache; from nothing; with nothing
/// edited, where only the failing module is made again and what waits for it stands as judged; without the record, where those modules are visited and left unopened; with a comment in
/// the modules above one that waits, which are then made from their texts, so that it is loaded; after a comment
/// in the failing module. (Until a module could be taken from a file in part, "taken from its file" meant "nothing to count but what was admitted".) The mend is taken up at once.
#[test]
fn the_command_prints_and_counts_the_same_in_every_run() {
    let p = Project::new("loop", &LOOP);
    let fresh = p.antt(None, &CHECK);
    assert_eq!(fresh.0, Some(1), "{}", fresh.2);
    assert_eq!(counts(&fresh.2), (8, 6, 6, 4, 3), "PREMISE: {}", fresh.2);
    let as_fresh = |what: &str| {
        let said = p.antt(Some("cache"), &CHECK);
        assert_eq!((said.0, &said.1), (fresh.0, &fresh.1), "{what}: {}", said.2);
        assert_eq!(counts(&said.2), counts(&fresh.2), "{what}: {}", said.2);
        said.2
    };
    as_fresh("from nothing");
    let second = as_fresh("the second run");
    assert_eq!(as_fresh("the third run"), second);
    // a module that waits says in its own line what was admitted of it and what was not
    let own_line = |stderr: &str, file: &str| -> String {
        let mut lines = stderr.lines().filter(|l| l.contains(file));
        lines
            .next_back()
            .unwrap_or_else(|| panic!("no line of {file} in:\n{stderr}"))
            .to_string()
    };
    let line = own_line(&second, "src/S1.antt");
    assert!(
        line.contains("1 declaration(s) admitted, 2 rejected")
            && line.contains("unchanged since it was last checked"),
        "{line}"
    );
    std::fs::remove_file(p.0.join("cache/judged")).expect("a record lay there");
    as_fresh("without the record");
    for (name, text) in LOOP.iter().filter(|(name, _)| ["K", "K2"].contains(name)) {
        p.write(name, &format!("{text}-- a comment\n"));
    }
    let opened = as_fresh("what stands above a module that waits is made again");
    assert!(
        own_line(&opened, "src/S.antt").contains("loaded from the cache"),
        "PREMISE: it is loaded: {opened}"
    );
    p.write("A", &format!("{FAILS}-- a comment\n"));
    as_fresh("a comment in the failing module");
    p.write("A", MENDED);
    let mended = p.antt(Some("cache"), &CHECK);
    assert_eq!(mended.0, Some(0), "{}{}", mended.1, mended.2);
    assert_eq!(counts(&mended.2), (8, 12, 0, 0, 0), "{}", mended.2);
}

/// `antt report DIR`: of every module the same verdict, the same counts and the same rows for what was not admitted, over no cache and over files in part, on each road. And it tells such a file
/// apart: where it is written, and of every module whether its own file rests on one.
#[test]
fn the_report_has_the_same_rows_and_tells_a_file_in_part_apart() {
    let p = Project::new("report", &LOOP);
    let fresh = p.report(None);
    let module = |doc: &Value, name: &str| -> Value {
        (doc["modules"].as_array().expect("modules").iter())
            .find(|m| m["name"] == name)
            .unwrap_or_else(|| panic!("{name} is not reported"))
            .clone()
    };
    // (a module's "declaration_reports" are of its declarations that are not simply admitted)
    let amiss =
        |m: &Value| -> Vec<Value> { m["declaration_reports"].as_array().expect("a list").clone() };
    let names = ["l.A", "l.Q", "l.S", "l.S1", "l.K", "l.K2", "l.D"];
    let mut found = Vec::new();
    for run in 1..=3 {
        let doc = p.report(Some("cache"));
        assert_eq!(
            (&doc["verdict"], &doc["exit_status"]),
            (&fresh["verdict"], &fresh["exit_status"]),
            "run {run}"
        );
        for sum in [
            "admitted",
            "not_admitted",
            "modules_with_errors",
            "modules_only_waiting",
        ] {
            let of = |doc: &Value| doc["libraries"][0]["sums"][sum].clone();
            assert!(of(&fresh).is_u64(), "PREMISE: {sum}");
            assert_eq!(of(&doc), of(&fresh), "{sum}, run {run}");
        }
        for name in names {
            let (now, first) = (module(&doc, name), module(&fresh, name));
            assert_eq!(now["verdict"], first["verdict"], "{name}, run {run}");
            assert_eq!(now["counts"], first["counts"], "{name}, run {run}");
            assert_eq!(amiss(&now), amiss(&first), "{name}, run {run}");
            assert!(
                name != "l.S1" || amiss(&now).len() == 2,
                "PREMISE: there are rows to hold"
            );
            // (what a run comes to where the very bytes lie already is not written again)
            assert_eq!(
                now["checked_file"]["file_written"],
                run == 1,
                "{name}, run {run}"
            );
            let rests = !["l.A", "l.D"].contains(&name);
            let in_part = ["l.A", "l.S", "l.S1", "l.K2"].contains(&name);
            assert_eq!(now["checked_file"]["in_part"], in_part, "{name}, run {run}");
            assert_eq!(
                now["checked_file"]["over_a_file_in_part"], rests,
                "{name}, run {run}"
            );
        }
        let of = |key: &str| -> Vec<String> {
            (names.iter())
                .map(|name| {
                    module(&doc, name)["checked_file"][key]
                        .as_str()
                        .expect("a word")
