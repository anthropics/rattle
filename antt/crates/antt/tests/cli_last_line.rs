
















                    .map_or(counts, |(counts, _)| counts)
                    .rsplit_once(", in ")
                counts
                modules,
                rest.strip_suffix(" declaration(s) admitted, 0 not")?,
            "2 module(s) (beside them 1 file that is no module), 1 declaration(s) admitted"
            "{tag}:\n{all}"
            ("src/A.antt", LAYOUT_ERROR),
            ("src/B.antt", USES_A),
            ("src/C.antt", NAT),
            ))
            .and_then(|line| line.split_once(" checked together: "))
            .args(args)
            .current_dir(&self.0)
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .expect("antt runs");
            .join(format!("antt-last-line-{tag}-{}", std::process::id()));
            .map_or("", |(_, counts)| {
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .output()
            // (every declaration of the library that was asked for is admitted)
            all,
            args: &["check", "--no-cache", "-j", "1", "--step-limit", "1", "."],
            args: &["check", "--no-cache", "-j", "1", "app"],
            args: CHECK,
            args: CHECK,
            args: CHECK,
            args: CHECK,
            args: CHECK,
            args: CHECK,
            args: CHECK,
            args: CHECK,
            args: CHECK,
            args: CHECK,
            code: out.status.code(),
            common::num_before(&said.counts, needle).is_some(),
            common::write(path, text).expect("a file");
            counts: "2 module(s), 1 file that is no module, 1 declaration(s) admitted, 0 not".to_string(),
            counts: "2 module(s), 1 library left unchecked, 1 declaration(s) admitted, 0 not".to_string(),
            counts: "2 module(s), 1 library left unchecked, 1 declaration(s) admitted, 0 not".to_string(),
            counts: "2 module(s), 1 more with errors among the dependencies, 1 declaration(s) admitted, 0 not".to_string(),
            counts: "3 module(s), 1 with errors, 1 declaration(s) admitted, 1 not".to_string(),
            counts: "3 module(s), 1 with errors, 2 declaration(s) admitted, 0 not".to_string(),
            counts: "3 module(s), 2 at a limit, 0 declaration(s) admitted, 2 not".to_string(),
            counts: "3 module(s), 2 declaration(s) admitted, 0 not".to_string(),
            counts: counts.to_string(),
            counts: format!("2 module(s), 1 with errors (1 stopped before the end, {STOPS}), 0 declaration(s) admitted, 0 not"),
            counts: format!("3 module(s), 1 with errors (1 stopped before the end, {STOPS}), 1 declaration(s) admitted, 0 not"),
            counts: format!("3 module(s), 1 with errors (1 stopped before the end, {STOPS}), 1 declaration(s) admitted, 0 not"),
            counts: format!("4 module(s), 2 with errors (2 stopped before the end, {STOPS}), 1 declaration(s) admitted, 0 not"),
            files.iter().partition(|(file, _)| file.starts_with('+'));
            files: &[("base/A.antt", wrong), ("app/Main.antt", "use base.A\n\nabbrev pub x : Type 1\nx = Type 0\n")],
            files: &[("src/A.antt", &late)],
            files: &[("src/A.antt", LAYOUT_ERROR), ("src/B.antt", USES_A), ("src/C.antt", NAT)],
            files: &[("src/A.antt", NAT), ("+src/Orphan.antt", NAT)],
            files: &[("src/A.antt", NAT), ("none/readme.txt", "nothing here")],
            files: &[("src/A.antt", NAT), ("src/B.antt", "abbrev x : Type 1\nx = (Type 0\n")],
            files: &[("src/A.antt", NAT), ("src/B.antt", "from l.A use nope\n\nabbrev pub x : Type 1\nx = Type 0\n")],
            files: &[("src/A.antt", NAT), ("src/B.antt", "from Nowhere use x\n\nabbrev pub y : Type 1\ny = Type 0\n")],
            files: &[("src/A.antt", NAT), ("src/B.antt", USES_A)],
            files: &[("src/A.antt", NAT), ("src/B.antt", USES_A)],
            files: &[("src/A.antt", NAT), ("src/B.antt", wrong)],
            files: &[("src/A.antt", NAT)],
            let path = self.0.join(file);
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: two,
            project: with_an_empty_one,
            project: with_an_empty_one,
            Some((
            status: 0,
            status: 1,
            status: 1,
            status: 1,
            status: 1,
            status: 1,
            status: 1,
            status: 1,
            status: 1,
            status: 2,
            status: 2,
            status: 3,
            std::fs::create_dir_all(path.parent().expect("in the folder")).expect("a directory");
            std::fs::write(self.0.join(&file[1..]), text).expect("a file");
            stdout,
            tag: "a-file-that-no-mod-line-names",
            tag: "a-layout-error",
            tag: "a-layout-error-behind-two-declarations",
            tag: "a-library-with-no-module",
            tag: "a-parse-error",
            tag: "a-rejected-declaration",
            tag: "a-scope-error-on-a-use-line",
            tag: "a-source-root-that-is-not-there",
            tag: "a-step-limit",
            tag: "a-use-line-that-names-no-module",
            tag: "an-error-in-a-dependency",
            tag: "in-order",
            });
        !said.counts.contains("stopped before the end of the file"),
        "4 module(s) (2 with errors, of these 2 stopped before the end, {STOPS}), 1 declaration(s) admitted"
        "4 module(s), 2 with errors (2 stopped before the end, {STOPS}), 1 declaration(s) admitted, 0 not"
        "4 module(s), 3 declaration(s) admitted, 0 not",
        "cold",
        "nothing came from the cache:\n{}",
        "stopped",
        "{NAT}\nabbrev pub z : ℕ\nz = zero\n\n{}",
        "{orphan}"
        "{tag}:\n{all}"
        &[
        &p.antt(over_the_cache),
        ("src/A.antt", NAT),
        ("src/B.antt", USES_A),
        ("src/C.antt", NAT),
        ),
        );
        .and_then(|(modules, rest)| {
        .is_some_and(|(modules, admitted)| number(modules) && number(admitted))
        // (a name that is not there is an error outside any declaration; a module that is not there stops the module)
        // (antt's tests cut the line at ", with ", behind which it tells of the dependencies' modules: this library has none)
        // (it is the LAST line that is read alone)
        0,
        ],
        assert!(
        assert!(!line.contains(", with "), "{line}");
        assert!(doc["stopped"].is_object(), "{file}:\n{}", said.stdout);
        assert_eq!(doc["verdict"], "rejected:user", "{file}:\n{}", said.stdout);
        assert_eq!(said.code, Some(1), "{file}:\n{}", said.all);
        assert_eq!(said.code, Some(1), "{}", said.all);
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        common::lay_project(&dir, project);
        for (file, text) in loose {
        for (file, text) in named {
        holds(case.tag, &p.antt(case.args), case.status, &case.counts);
        LAYOUT_ERROR.replace('ℕ', "𝔹")
        let (loose, named): (Vec<_>, Vec<_>) =
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let all = stdout.clone() + &String::from_utf8_lossy(&out.stderr);
        let counts = (all.lines().last())
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let doc: serde_json::Value = serde_json::from_str(&said.stdout).expect("JSON");
        let line = (said.all.lines()).find(|line| line.contains(": library `l`: "));
        let line = line.expect("the library's line").to_string();
        let out = Command::new(common::antt_program())
        let p = Project::new(case.tag, case.project);
        let p = Project::new(tag, ONE_LIBRARY);
        let said = p.antt(&["report", "--no-cache", file]);
        let said = p.antt(CHECK);
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        line
        orphan.contains(
        p.write(case.files);
        p.write(files);
        Project(dir)
        Said {
        said.all
        said.all.contains(" unchanged, loaded from the cache"),
        std::fs::create_dir_all(&dir).expect("a directory");
        }
        }
        }
        })
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
    (counts.split_once(" module(s), "))
    );
    );
    );
    );
    );
    );
    );
    );
    // (a phrase of a module's own line, which outside scripts count)
    // (antt's tests and outside scripts find the counts by these words, each by its first occurrence)
    // (Each library has one module more than is written here: its root, which these tests' kit lays.)
    // (PREMISE)
    // (two declarations in order stand before the error, and are in no count either)
    /// [`Project::write`]
    /// [`Said::counts`]
    /// antt's arguments
    /// both streams
    /// that, so no `mod` line names it.
    /// the counts behind "checked together: ", less the seconds
    /// the exit status
    /// the project file
    /// Writes `files`. These tests' kit then lays each library's root, with a `mod` line for each file. A path that begins with `+` is written after
    ]);
    ];
    all: String,
    args: &'a [&'a str],
    assert!(
    assert!(
    assert!(
    assert!(stopped.contains(&expected), "{stopped}");
    assert_eq!(reads_as_a_pass(&said.counts), status == 0, "{tag}:\n{all}");
    assert_eq!(said.code, Some(status), "{tag}:\n{all}");
    assert_eq!(said.counts, counts, "{tag}:\n{all}");
    code: Option<i32>,
    counts: String,
    counts: String,
    files: &'a [(&'a str, &'a str)],
    fn antt(&self, args: &[&str]) -> Said {
    fn drop(&mut self) {
    fn new(tag: &str, project: &str) -> Project {
    fn write(&self, files: &[(&str, &str)]) {
    for case in &cases {
    for file in ["src/A.antt", "src/B.antt"] {
    for needle in [" module(s)", " declaration(s) admitted", " not"] {
    holds(
    holds("warm", &said, 1, &counts);
    let all = &said.all;
    let cases = [
    let counts = format!(
    let expected = format!(
    let late = format!(
    let line_of = |tag: &str, files: &[(&str, &str)]| {
    let number = |text: &str| !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit());
    let orphan = line_of("orphan", &[("src/A.antt", NAT), ("+src/Orphan.antt", NAT)]);
    let over_the_cache = &["check", "-j", "1", "."];
    let p = Project::new("report", ONE_LIBRARY);
    let p = Project::new("warm", ONE_LIBRARY);
    let said = p.antt(over_the_cache);
    let stopped = line_of(
    let two = r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#;
    let with_an_empty_one = r#"{"name": "none", "src": "none", "mounts": {"l": "src"}}"#;
    let wrong = "abbrev wrong : Type 0\nwrong = Type 0\n";
    p.write(&[
    p.write(&[("src/A.antt", LAYOUT_ERROR), ("src/B.antt", USES_A)]);
    p.write(&[("src/A.antt", LAYOUT_ERROR)]);
    project: &'a str,
    status: i32,
    stdout: String,
    tag: &'a str,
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
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! exit status is other than 0. The counts of declarations in it can: a module that stops (at a layout error, a parse error, a `use` line that names a
//! module with errors) has few declarations in them, or none. So the line says what is amiss behind its count of modules. Where all is in order it
//! reads as it always has. (A program goes by the exit status: the counts themselves are as they were.)
//! The last line of `antt check` over a project, "… checked together: …". People read that line alone, so it must never look like a pass where the
/// (items at column 5, and then a line at column 3)
/// A library's own line says it too.
/// A project in a folder of its own, removed on drop.
/// A project, how antt is run over it, and what is to come of that.
/// Over a warm cache, as it was met: all is checked and cached, then a file gets a layout error.
/// What `antt report` says of a file that stops at a layout error, and of one that imports it: neither can be read as a pass.
/// What a run of antt said.
/// What holds of every run: the line is the last, it reads as a pass only where the status is 0, and those who find its counts by their words still do.
/// Whether a person would take the line for a pass: a count of modules, of declarations admitted, and "0 not", with nothing between.
const CHECK: &[&str] = &["check", "--no-cache", "-j", "1", "."];
const LAYOUT_ERROR: &str = "pub data ℕ : Type 0 where\n    zero : ℕ\n  suc : ℕ → ℕ\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const ONE_LIBRARY: &str = r#"{"name": "l"}"#;
const STOPS: &str = "so the counts may fall short";
const USES_A: &str = "from l.A use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n";
fn a_librarys_line_says_what_is_amiss_in_it() {
fn holds(tag: &str, said: &Said, status: i32, counts: &str) {
fn reads_as_a_pass(counts: &str) -> bool {
fn so_over_a_warm_cache() {
fn the_last_line_never_reads_as_a_pass_where_the_exit_status_is_not_0() {
fn the_report_of_a_file_that_stopped_is_no_pass() {
impl Drop for Project {
impl Project {
mod common;
struct Case<'a> {
struct Project(std::path::PathBuf);
struct Said {
use std::process::Command;
}
}
}
}
}
}
}
}
}
}
