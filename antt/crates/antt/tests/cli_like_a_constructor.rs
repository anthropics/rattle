













                "antt-like-a-constructor-{tag}-{}",
                std::process::id()
            !all.contains(": note: this pattern binds"),
            "src/App.antt: 1 declaration(s) admitted (unchanged since it was last checked"
            "{args:?}:\n{all}"
            ));
            .args(args)
            .current_dir(&self.0)
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .expect("antt runs");
            .join(format!(
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .output()
        "PREMISE: App came from the cache:\n{warm}"
        "PREMISE: p was installed from its record:\n{replayed}"
        "warning: this pattern binds a variable at a type that takes too long to compute: `op`";
        "{replayed}"
        &["check", "--no-cache", "-j", "1", "."][..],
        &["check", "--no-cache", "src/App.antt"][..],
        (code, places(&replayed)),
        (out.status.code(), stdout, all)
        (Some(0), vec!["src/App.antt:8:26"]),
        ),
        );
        .collect()
        .collect();
        .filter_map(|line| line.trim_start_matches("./").split_once(SAYS))
        .flat_map(|d| d["notes"].as_array().expect("a list"))
        .map(|(place, _)| place)
        assert!(
        assert!(code == Some(0) && told, "{all}");
        assert_eq!(code, Some(0), "{args:?}:\n{all}");
        assert_eq!(places(&all), [AT], "{args:?}:\n{all}");
        common::write(dir.join("antt-project.json"), project).expect("a file");
        common::write(dir.join("src/App.antt"), APP).expect("a file");
        common::write(dir.join("src/Nat.antt"), NAT).expect("a file");
        common::write(p.0.join("src/App.antt"), text).expect("a file");
        let (code, _, all) = p.antt(&["check", "-j", "1", "."]);
        let (code, _, all) = p.antt(args);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let all = stdout.clone() + &String::from_utf8_lossy(&out.stderr);
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let out = Command::new(common::antt_program())
        let project = r#"{"name": "l"}"#;
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let told = all.contains(&format!("src/App.antt:{at}: {says}"));
        Project(dir)
        replayed.contains("installed from"),
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        warm.contains(
    );
    );
    );
    // a declaration is put in BEFORE `p`, which is installed from its record: the warning's place moves with the text, three lines down
    // the checked file is loaded whole
    /// The exit status, standard output, and both streams.
    ] {
    all.lines()
    assert!(
    assert!(
    assert_eq!(
    assert_eq!((code, places(&cold)), (Some(0), vec![AT]), "{cold}");
    assert_eq!((code, places(&warm)), (Some(0), vec![AT]), "{warm}");
    assert_eq!(code, Some(0), "{all}");
    assert_eq!(doc["verdict"], "accepted", "{stdout}");
    assert_eq!(notes.len(), 1, "{stdout}");
    assert_eq!(notes[0]["kind"], "variable-like-a-constructor", "{stdout}");
    common::write(p.0.join("src/App.antt"), edited).expect("a file");
    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
    fn drop(&mut self) {
    fn new(tag: &str) -> Project {
    for (text, at) in [(app, "16:12"), (app, "16:12"), (&edited, "19:12")] {
    for args in [
    let (code, _, cold) = p.antt(over_the_cache);
    let (code, _, replayed) = p.antt(over_the_cache);
    let (code, _, warm) = p.antt(over_the_cache);
    let (code, stdout, all) = p.antt(&["report", "--no-cache", "src/App.antt"]);
    let app = "from l.Nat use ℕ, zero, suc\n\ndata Side : Type 0 where\n  up : Side\n\nabbrev Slow : ℕ → Type 0\nSlow zero = Side\nSlow (suc n) = Slow n\n\ndata Holder : Type 0 where\n  none : Holder\n  holding : Slow 200000 → Holder\n\nabbrev p : Holder → ℕ\np none = zero\np (holding op) = zero\n";
    let before = "abbrev p : Holder → ℕ\n";
    let before = "abbrev pub p : ℕ → ℕ\n";
    let doc: serde_json::Value = serde_json::from_str(&stdout).expect("JSON");
    let edited = APP.replace(before, &format!("abbrev pub q : ℕ\nq = z0\n\n{before}"));
    let edited = app.replace(before, &format!("abbrev q : ℕ\nq = zero\n\n{before}"));
    let notes: Vec<&serde_json::Value> = (doc["declarations"].as_array().expect("a list").iter())
    let over_the_cache = &["check", "-j", "1", "."];
    let p = Project::new("cache");
    let p = Project::new("dear");
    let p = Project::new("json");
    let p = Project::new("label");
    let says =
    }
    }
    }
    }
    }
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! exit status, the kind in `antt report`'s JSON, and, above all, that a run over the cache says it again: from a checked file that is loaded
//! The warning of a pattern's variable that is spelled like a constructor of its type, through the command line: its label, the
//! whole, and from a declaration's record where the file has been edited elsewhere.
/// `zero` is imported as `z0` alone, so the nested `zero` binds a variable.
/// A project in a folder of its own, removed on drop.
/// The nested `zero` of [`APP`].
/// The places at which the warning is printed. (A check of a folder writes a file's path with `./` before it.)
/// What follows the place.
const APP: &str = "from l.Nat use ℕ, suc\nfrom l.Nat use zero as z0\n\nabbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n";
const AT: &str = "src/App.antt:5:26";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const SAYS: &str = ": warning: this pattern binds a variable spelled like a constructor: `zero` matches every `ℕ` here";
fn a_run_over_the_cache_says_it_again() {
fn a_type_that_takes_too_long_is_told_over_the_cache_too() {
fn it_is_labeled_a_warning_and_the_text_is_accepted() {
fn places(all: &str) -> Vec<&str> {
fn the_report_gives_it_a_kind() {
impl Drop for Project {
impl Project {
mod common;
struct Project(std::path::PathBuf);
use std::process::Command;
}
}
}
}
}
}
}
