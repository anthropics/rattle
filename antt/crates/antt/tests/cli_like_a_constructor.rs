// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The warning of a pattern's variable that is spelled like a constructor of its type, through the command line: its label, the
//! exit status, the kind in `antt report`'s JSON, and, above all, that a run over the cache says it again: from a checked file that is loaded
//! whole, and from a declaration's record where the file has been edited elsewhere.

mod common;

use std::process::Command;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
/// `zero` is imported as `z0` alone, so the nested `zero` binds a variable.
const APP: &str = "from l.Nat use ℕ, suc\nfrom l.Nat use zero as z0\n\nabbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n";
/// What follows the place.
const SAYS: &str = ": warning: this pattern binds a variable spelled like a constructor: `zero` matches every `ℕ` here";

/// A project in a folder of its own, removed on drop.
struct Project(std::path::PathBuf);

impl Project {
    fn new(tag: &str) -> Project {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!(
                "antt-like-a-constructor-{tag}-{}",
                std::process::id()
            ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        let project = r#"{"name": "l"}"#;
        common::write(dir.join("antt-project.json"), project).expect("a file");
        common::write(dir.join("src/Nat.antt"), NAT).expect("a file");
        common::write(dir.join("src/App.antt"), APP).expect("a file");
        Project(dir)
    }

    /// The exit status, standard output, and both streams.
    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .expect("antt runs");
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let all = stdout.clone() + &String::from_utf8_lossy(&out.stderr);
        (out.status.code(), stdout, all)
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The places at which the warning is printed. (A check of a folder writes a file's path with `./` before it.)
fn places(all: &str) -> Vec<&str> {
    all.lines()
        .filter_map(|line| line.trim_start_matches("./").split_once(SAYS))
        .map(|(place, _)| place)
        .collect()
}

/// The nested `zero` of [`APP`].
const AT: &str = "src/App.antt:5:26";

#[test]
fn it_is_labeled_a_warning_and_the_text_is_accepted() {
    let p = Project::new("label");
    for args in [
        &["check", "--no-cache", "-j", "1", "."][..],
