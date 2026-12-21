// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The last line of `antt check` over a project, "… checked together: …". People read that line alone, so it must never look like a pass where the
//! exit status is other than 0. The counts of declarations in it can: a module that stops (at a layout error, a parse error, a `use` line that names a
//! module with errors) has few declarations in them, or none. So the line says what is amiss behind its count of modules. Where all is in order it
//! reads as it always has. (A program goes by the exit status: the counts themselves are as they were.)

mod common;

use std::process::Command;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const USES_A: &str = "from l.A use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n";
/// (items at column 5, and then a line at column 3)
const LAYOUT_ERROR: &str = "pub data ℕ : Type 0 where\n    zero : ℕ\n  suc : ℕ → ℕ\n";
const ONE_LIBRARY: &str = r#"{"name": "l"}"#;
const CHECK: &[&str] = &["check", "--no-cache", "-j", "1", "."];
const STOPS: &str = "so the counts may fall short";

/// A project in a folder of its own, removed on drop.
struct Project(std::path::PathBuf);

/// What a run of antt said.
struct Said {
    code: Option<i32>,
    /// the counts behind "checked together: ", less the seconds
    counts: String,
    stdout: String,
    /// both streams
    all: String,
}

impl Project {
    fn new(tag: &str, project: &str) -> Project {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-last-line-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a directory");
        common::lay_project(&dir, project);
        Project(dir)
    }

    /// Writes `files`. These tests' kit then lays each library's root, with a `mod` line for each file. A path that begins with `+` is written after
    /// that, so no `mod` line names it.
    fn write(&self, files: &[(&str, &str)]) {
        let (loose, named): (Vec<_>, Vec<_>) =
            files.iter().partition(|(file, _)| file.starts_with('+'));
        for (file, text) in named {
            let path = self.0.join(file);
            std::fs::create_dir_all(path.parent().expect("in the folder")).expect("a directory");
            common::write(path, text).expect("a file");
        }
        for (file, text) in loose {
            std::fs::write(self.0.join(&file[1..]), text).expect("a file");
        }
    }

    fn antt(&self, args: &[&str]) -> Said {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .expect("antt runs");
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let all = stdout.clone() + &String::from_utf8_lossy(&out.stderr);
        // (it is the LAST line that is read alone)
        let counts = (all.lines().last())
            .and_then(|line| line.split_once(" checked together: "))
            .map_or("", |(_, counts)| {
                counts
                    .rsplit_once(", in ")
                    .map_or(counts, |(counts, _)| counts)
            });
        Said {
            code: out.status.code(),
            counts: counts.to_string(),
            stdout,
            all,
        }
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Whether a person would take the line for a pass: a count of modules, of declarations admitted, and "0 not", with nothing between.
fn reads_as_a_pass(counts: &str) -> bool {
    let number = |text: &str| !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit());
    (counts.split_once(" module(s), "))
        .and_then(|(modules, rest)| {
            Some((
                modules,
                rest.strip_suffix(" declaration(s) admitted, 0 not")?,
            ))
        })
        .is_some_and(|(modules, admitted)| number(modules) && number(admitted))
}

/// What holds of every run: the line is the last, it reads as a pass only where the status is 0, and those who find its counts by their words still do.
#[track_caller]
fn holds(tag: &str, said: &Said, status: i32, counts: &str) {
    let all = &said.all;
    assert_eq!(said.code, Some(status), "{tag}:\n{all}");
    assert_eq!(said.counts, counts, "{tag}:\n{all}");
    assert_eq!(reads_as_a_pass(&said.counts), status == 0, "{tag}:\n{all}");
    // (antt's tests and outside scripts find the counts by these words, each by its first occurrence)
    for needle in [" module(s)", " declaration(s) admitted", " not"] {
        assert!(
            common::num_before(&said.counts, needle).is_some(),
            "{tag}:\n{all}"
        );
    }
    // (a phrase of a module's own line, which outside scripts count)
    assert!(
        !said.counts.contains("stopped before the end of the file"),
        "{tag}:\n{all}"
    );
}

/// A project, how antt is run over it, and what is to come of that.
struct Case<'a> {
    tag: &'a str,
    /// the project file
    project: &'a str,
    /// [`Project::write`]
    files: &'a [(&'a str, &'a str)],
    /// antt's arguments
    args: &'a [&'a str],
    /// the exit status
    status: i32,
    /// [`Said::counts`]
    counts: String,
}

#[test]
fn the_last_line_never_reads_as_a_pass_where_the_exit_status_is_not_0() {
    let two = r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#;
    let with_an_empty_one = r#"{"name": "none", "src": "none", "mounts": {"l": "src"}}"#;
    let wrong = "abbrev wrong : Type 0\nwrong = Type 0\n";
    // (two declarations in order stand before the error, and are in no count either)
    let late = format!(
        "{NAT}\nabbrev pub z : ℕ\nz = zero\n\n{}",
        LAYOUT_ERROR.replace('ℕ', "𝔹")
    );
    // (Each library has one module more than is written here: its root, which these tests' kit lays.)
    let cases = [
        Case {
            tag: "in-order",
            project: ONE_LIBRARY,
            files: &[("src/A.antt", NAT), ("src/B.antt", USES_A)],
            args: CHECK,
            status: 0,
            counts: "3 module(s), 2 declaration(s) admitted, 0 not".to_string(),
        },
        Case {
            tag: "a-layout-error",
            project: ONE_LIBRARY,
            files: &[("src/A.antt", LAYOUT_ERROR), ("src/B.antt", USES_A), ("src/C.antt", NAT)],
            args: CHECK,
            status: 1,
            counts: format!("4 module(s), 2 with errors (2 stopped before the end, {STOPS}), 1 declaration(s) admitted, 0 not"),
        },
