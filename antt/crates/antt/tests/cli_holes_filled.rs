





















                .collect(),
                .is_some_and(|(_, rest)| rest.starts_with(|c: char| c.is_ascii_digit()))
                .map(|name| name.as_str().expect("a name").to_string())
                entry.file_name().to_string_lossy().into_owned(),
                std::fs::read(entry.path()).expect("a checked file"),
            "accepted:with-holes".to_string(),
            "from first.Code use Two, a, b, k\n\npub t : (e : Path Two (k b) b) (P : Two → Two → Type 0) → P b (k a) → P (k b) (k a)\nunfolding k\nt e P p = rw e p\n",
            "third/src/Use.antt",
            &[&["report"], flags, &["third/src/Use.antt"]].concat(),
            (
            (assumed.iter())
            (fresh.0, &fresh.1, fresh.2.admitted, fresh.2.rejected),
            (kept.0, &kept.1, kept.2.admitted, kept.2.rejected),
            (line.split_once(".antt:"))
            )
            + &String::from_utf8_lossy(&out.stderr);
            .args(args)
            .collect();
            .current_dir(self.0.join("project"))
            .env("ANTT_CACHE_DIR", self.0.join(cache))
            .env_remove("ANTT_CACHE_DEBUG")
            .expect("antt runs")
            .expect("the cache's folder")
            .flatten())
            .join(format!("antt-holes-filled-{tag}-{}", std::process::id()));
            .map(str::to_string)
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .output()
            cache,
            doc["verdict"].as_str().expect("a verdict").to_string(),
            let path = self.0.join("project").join(path);
            path.is_file() && path.extension().is_some_and(|suffix| suffix == "oantt")
            serde_json::from_slice(&out.stdout).expect("one JSON document");
            std::fs::create_dir_all(path.parent().expect("it is in a folder")).expect("a folder");
            std::fs::write(path, text).expect("a file");
            vec!["first.Code.hole".to_string(), "second.Thm.hole".to_string()]
        "antt-project.json",
        "antt-project.json",
        "first/src/Proof.antt",
        "from second.Spec use Two, b, Good, good\nfrom first.Proof use helper\n\npub thm : (t : Two) → Good b\nthm t = helper good\n",
        "from second.Spec use Two, Good\n\npub thm : (t : Two) → Good t\nthm = ?\n",
        "from second.Thm use thm\nfrom second.Spec use Good, a\n\npub uses : Good a\nuses = thm a\n",
        "pub from first.Code use Two, a, b\n\npub data Good (t : Two) : Type 0 where\n  good : Good t\n",
        "pub helper {ℓ} : {A : Type ℓ} → A → A\nhelper x = x\n",
        "second/antt-project.json",
        "second/src/Spec.antt",
        "second/src/Thm.antt",
        "second/src/Thm.antt",
        "third/src/Use.antt",
        (
        (
        (
        ("accepted".to_string(), Vec::new())
        ("first/src/Code.antt", &holed),
        ("first/src/Lib.antt", "pub mod Code\n"),
        ("third/src/Lib.antt", "pub mod Use\n"),
        (kept.0, kept.2)
        (out.status.code(), errors, told)
        (std::fs::read_dir(self.0.join(cache))
        )
        )
        ),
        );
        );
        ..THIRD_TAKEN
        .collect()
        .filter(|entry| is_checked_file(&entry.path()))
        .map(|entry| {
        // (`FILE.antt:LINE:COLUMN: KIND: …`)
        assert_eq!(
        Command::new(common::antt_program())
        errors.sort();
        for (path, text) in texts {
        let (kept, fresh) = (self.check("kept", &[]), self.check("fresh", &[]));
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let assumed = doc["trust"]["assumed"].as_array().expect("a list");
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let doc: serde_json::Value =
        let is_an_error = |line: &&str| {
        let is_checked_file = |path: &Path| {
        let mut errors: Vec<String> = (printed.lines().filter(is_an_error))
        let out = self.antt(
        let out = self.antt(cache, &[&["check"], flags, &["third/src"]].concat());
        let printed = String::from_utf8_lossy(&out.stdout).into_owned()
        let told = common::lib_summary(&printed, "third");
        let work = Work(dir);
        loaded: 1,
        r#"{"name":"second","mounts":{"first":"../first"}}"#,
        r#"{"name":"third","src":"third/src","mounts":{"first":"first"}}"#,
        r#"{"name":"third","src":"third/src","mounts":{"second":"second"}}"#,
        work
        work.reported("kept", &["--allow-holes"]),
        work.reported("kept", &[]),
        work.write(projects);
        }
        })
        };
        };
    "first/src/Code.antt",
    "first/src/Code.antt",
    "from second.Spec use Two, Good, good\nfrom first.Proof use helper\n\npub thm : (t : Two) → Good t\nthm t = helper good\n",
    "from second.Spec use Two, Good\n\nhole : (t : Two) → Good t\nhole = ?\n\npub thm : (t : Two) → Good t\nthm = hole\n",
    "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\nhole : Two → Two\nhole = ?\n\npub flip : Two → Two\nflip = hole\n",
    "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\npub flip : Two → Two\nflip a = b\nflip b = a\n",
    "second/src/Thm.antt",
    "second/src/Thm.antt",
    (
    (
    (
    (
    (
    (
    ("first/src/Lib.antt", "pub mod Code\npub mod Proof\n"),
    ("second/src/Lib.antt", "pub mod Spec\npub mod Thm\n"),
    ("third/src/Lib.antt", "pub mod Use\n"),
    ),
    ),
    ),
    ),
    ),
    ),
    );
    );
    );
    );
    /// `antt` with `args`, over the cache `cache`.
    /// A check of `third`: its exit status, its errors, sorted, and the numbers of its summary line.
    /// status, the errors, and how many declarations are admitted and rejected. Returns the status and the numbers of the first.
    /// The check without the flag over the cache `kept`, which must say what the same check into the empty cache `fresh` says: the exit
    /// The checked files that lie directly in the cache `cache`, each by its name. (The saved records lie in a folder of their own.)
    /// What `antt report` says of `third.Use`: the verdict, and the definitions that it lists as assumed.
    ]);
    admitted: 1,
    assert_eq!(
    assert_eq!(
    assert_eq!((status, told.admitted, told.rejected), (Some(1), 0, 1));
    assert_eq!((status, told.admitted, told.rejected), (Some(1), 0, 1));
    assert_eq!(fresh.len(), 6, "{:?}", fresh.keys());
    assert_eq!(kept, fresh);
    assert_eq!(work.check("kept", &["--allow-holes"]).0, Some(0));
    assert_eq!(work.check("kept", &["--allow-holes"]).0, Some(0));
    assert_eq!(work.finishing_check(), (Some(0), one_taken));
    assert_eq!(work.finishing_check(), (Some(0), THIRD_TAKEN));
    deps: 4,
    deps_loaded: 1,
    FIRST,
    FIRST,
    fn antt(&self, cache: &str, args: &[&str]) -> Output {
    fn check(&self, cache: &str, flags: &[&str]) -> (Option<i32>, Vec<String>, common::LibSummary) {
    fn checked_files(&self, cache: &str) -> BTreeMap<String, Vec<u8>> {
    fn drop(&mut self) {
    fn finishing_check(&self) -> (Option<i32>, common::LibSummary) {
    fn new(tag: &str, projects: &[(&str, &str)]) -> Work {
    fn reported(&self, cache: &str, flags: &[&str]) -> (String, Vec<String>) {
    fn write(&self, texts: &[(&str, &str)]) {
    let (kept, fresh) = (work.checked_files("kept"), work.checked_files("fresh"));
    let (status, told) = work.finishing_check();
    let (status, told) = work.finishing_check();
    let bare = (
    let finished = format!("{two}g : Two → Two\ng x = a\n\n{k}");
    let holed = format!("{two}pub hole : Two → Two\nhole = ?\n\ng : Two → Two\ng = hole\n\n{k}");
    let k = "unfoldable pub k : Two → Two\nunfolding g\nk x = g x\n";
    let one_taken = common::LibSummary {
    let other = (
    let two = "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\n";
    let work = begun("bare", bare);
    let work = begun("taken", THM_HOLED);
    let work = begun("type", THM_HOLED);
    let work = Work::new("body", FIRST_AND_THIRD);
    let work = Work::new(tag, THREE);
    loaded: 2,
    modules: 2,
    rejected: 0,
    work
    work.write(&[
    work.write(&[("first/src/Code.antt", &finished)]);
    work.write(&[CODE, other]);
    work.write(&[CODE, THM]);
    work.write(&[CODE, THM]);
    work.write(&[CODE_HOLED, thm_holed]);
    work.write(FIXED);
    }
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
);
);
);
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An author works under `--allow-holes`, fills the holes, and runs a check without the flag over the same cache. That run is given checked
//! files of modules that import a module that had a hole. It takes those that are still valid and elaborates
//! the other modules again. Each test holds what it says to what a check into an empty cache says.
/// `first.Proof`, which nothing reached while `second.Thm` had its hole.
/// `k b` differ, so `rw` rewrites one place and `p` fits. Once `g` computes both are `a`, `rw` rewrites both, and `p` does not fit. So `third.Use`
/// `thm = ?` is the common shape of unfinished work. Such a theorem is no abstract definition, so what `third.Use` recorded of it differs
/// A project and its cache, in a folder of one test's own that is removed when the test ends.
/// Both of `third`'s modules come from the cache. Of the four that it reaches, the two that were edited are elaborated, and so is
/// from the finished theorem.
/// its type. So what a reader records of `thm` does not change when the hole is filled.
/// passes over the hole and is refused over the finished text.
/// The hole lies under a body that `third.Use` can unfold: `k` is `unfoldable`, and its `unfolding` line names `g`. With `g` stuck, `k a` and
/// The project with its two holes, checked under the flag into the cache `kept`.
/// The same two modules, finished.
/// Two modules with a hole each. The hole is a private definition, and `thm`, which rests on it, is abstract like any other: a reader sees only
/// What no test edits. `third.Use` rests on `second.Thm`'s theorem, whose statement is over a type of `first`.
];
];
];
const CODE: (&str, &str) = (
const CODE_HOLED: (&str, &str) = (
const FIRST: (&str, &str) = ("first/antt-project.json", r#"{"name":"first"}"#);
const FIRST_AND_THIRD: &[(&str, &str)] = &[
const FIXED: &[(&str, &str)] = &[
const THIRD_TAKEN: common::LibSummary = common::LibSummary {
const THM: (&str, &str) = (
const THM_HOLED: (&str, &str) = (
const THREE: &[(&str, &str)] = &[
fn a_module_above_a_theorem_that_was_itself_a_hole_is_elaborated_again() {
fn a_reader_that_unfolds_the_filling_is_checked_against_it() {
fn a_theorem_that_is_finished_at_another_type_is_refused_above() {
fn after_the_holes_are_filled_a_plain_check_takes_the_files_above_them() {
fn begun(tag: &str, thm_holed: (&str, &str)) -> Work {
impl Drop for Work {
impl Work {
mod common;
struct Work(PathBuf);
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
}
}
}
}
}
}
}
};
