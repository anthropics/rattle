// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The verdicts at a limit through the command line (docs/elaborator/s5-metavariables.md §5.7): a refusal at a
//! limit (here the term arena, the stack and the step limit) is no rejection. `antt check` says so in a line of
//! its own and exits 3, and `antt report` gives the verdict (`out-of-memory`, `out-of-stack`, `step-limit`) and
//! names the limit.

mod common;

use std::process::Command;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";

const UP: &str = "abbrev up : ℕ → ℕ\nup n = suc n\n";

/// A fresh directory, removed on drop.
struct Dir(std::path::PathBuf);

impl Dir {
    fn new(tag: &str) -> Dir {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-out-of-room-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a directory");
        common::scratch_project(&dir);
        Dir(dir)
    }

    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .expect("antt runs");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The verdict of `antt report`'s JSON, and the `limit` of each error in it.
fn verdict_and_limits(json: &str) -> (String, Vec<String>) {
    let after = |line: &str| line.split('"').nth(3).unwrap_or_default().to_string();
    let field = |name: &str| {
        let key = format!("\"{name}\":");
        (json.lines().filter(|l| l.trim_start().starts_with(&key)))
            .map(after)
            .collect::<Vec<_>>()
    };
    (field("verdict").pop().unwrap_or_default(), field("limit"))
}

/// A module that only waits on one that could not be checked does not make a directory's check a
/// rejection; beside a module with an error of the user's it is one.
#[test]
fn a_directory_in_which_one_module_waits_on_another_that_could_not_be_checked() {
    let dir = Dir::new("waits");
    std::fs::create_dir_all(dir.0.join("src")).expect("a directory");
    let project = r#"{"name": "l"}"#;
    common::write(dir.0.join("antt-project.json"), project).expect("a file");
    // (deep enough for the elaborator's recursion to meet the stack, not for the parser's)
    let (open, close) = ("up (".repeat(400_000), ")".repeat(400_000));
    let a = format!("{NAT}{UP}abbrev pub big : ℕ\nbig = {open}zero{close}\n");
    common::write(dir.0.join("src/A.antt"), a).expect("a file");
    let b = "from l.A use ℕ, big\n\nabbrev pub uses : ℕ\nuses = big\n";
    common::write(dir.0.join("src/B.antt"), b).expect("a file");
    for jobs in ["1", "2"] {
        let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", jobs, "."]);
        assert_eq!(code, Some(3), "-j {jobs}: {out}\n{err}");
    }
    let (code, out, err) = dir.antt(&["check", "--no-cache", "src/B.antt"]);
    assert_eq!(code, Some(3), "{out}\n{err}");
    common::write(
        dir.0.join("src/C.antt"),
        "abbrev wrong : Type 0\nwrong = Type 0\n",
    )
    .expect("a file");
    let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", "1", "."]);
    assert_eq!(code, Some(1), "{out}\n{err}");
}

/// The same across libraries: in the session of a library that depends on them, a dependency's module that
/// only waits on another that ran out of stack does not make the directory's check a rejection either.
#[test]
fn a_dependencys_module_that_waits_on_another_that_ran_out_of_stack() {
    let dir = Dir::new("deps");
    for sub in ["app", "base"] {
        std::fs::create_dir_all(dir.0.join(sub)).expect("a directory");
    }
    let project = r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#;
    common::lay_project(&dir.0, project);
    let (open, close) = ("up (".repeat(400_000), ")".repeat(400_000));
    let a = format!("{NAT}{UP}abbrev pub big : ℕ\nbig = {open}zero{close}\n");
    common::write(dir.0.join("base/A.antt"), a).expect("a file");
    let b = "from base.A use ℕ, big\n\nabbrev pub uses : ℕ\nuses = big\n\nabbrev pub fine : Type 1\nfine = Type 0\n";
    common::write(dir.0.join("base/B.antt"), b).expect("a file");
    let main = "from base.B use fine\n\nabbrev pub x : Type 1\nx = fine\n";
    common::write(dir.0.join("app/Main.antt"), main).expect("a file");
    let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", "1", "."]);
    assert_eq!(code, Some(3), "{out}\n{err}");
    let (code, out, err) = dir.antt(&["check", "--no-cache", "app/Main.antt"]);
    assert_eq!(code, Some(3), "{out}\n{err}");
}

/// A file whose import the parser stopped for the stack stops at its `use` line, and is not rejected: that error says
/// which limit is behind it. The same for a file that imports that one, and for their folder. An import that does not
/// parse is refused, and so is what imports it.
#[test]
fn a_file_whose_import_met_the_stack_could_not_be_told() {
    let dir = Dir::new("import");
    std::fs::create_dir_all(dir.0.join("src")).expect("a directory");
    let project = r#"{"name": "l"}"#;
    common::write(dir.0.join("antt-project.json"), project).expect("a file");
    let (open, close) = ("suc (".repeat(3_000_000), ")".repeat(3_000_000));
    let a = format!("{NAT}abbrev pub n : ℕ\nn = {open}zero{close}\n");
    common::write(dir.0.join("src/A.antt"), a).expect("a file");
    let b = "from l.A use ℕ\n\nabbrev pub x : Type 1\nx = Type 0\n";
    common::write(dir.0.join("src/B.antt"), b).expect("a file");
    let c = "from l.B use x\n\nabbrev pub y : Type 1\ny = x\n";
    common::write(dir.0.join("src/C.antt"), c).expect("a file");
    let (code, out, err) = dir.antt(&["check", "--no-cache", "src/B.antt"]);
    assert_eq!(code, Some(3), "{out}\n{err}");
    assert!(err.contains("verdict out-of-stack:"), "{err}");
    let told = "src/B.antt:1:6: Scope: module `l.A`: could not be checked, because a limit was met (deep nesting";
    assert!(out.contains(told) || err.contains(told), "{out}\n{err}");
    for file in ["src/B.antt", "src/C.antt"] {
        let (code, out, err) = dir.antt(&["report", "--no-cache", file]);
        assert_eq!(code, Some(3), "{file}: {err}");
        let (verdict, limits) = verdict_and_limits(&out);
        assert_eq!(verdict, "out-of-stack", "{file}: {out}");
        // (the file's own stop, and that of each module beneath it)
        assert!(
            limits.len() >= 2 && limits.iter().all(|l| l == "stack"),
            "{file}: {limits:?}"
        );
    }
    for jobs in ["1", "2"] {
        let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", jobs, "."]);
        assert_eq!(code, Some(3), "-j {jobs}: {out}\n{err}");
    }
    // beside a `use` line that names no module the file is refused, whichever of the two lines comes first
    for (file, lines) in [
        ("src/D.antt", "from l.A use ℕ\nfrom Nope use x\n"),
        ("src/E.antt", "from Nope use x\nfrom l.A use ℕ\n"),
    ] {
        common::write(dir.0.join(file), lines).expect("a file");
        let (code, out, err) = dir.antt(&["check", "--no-cache", file]);
        assert_eq!(code, Some(1), "{file}: {out}\n{err}");
