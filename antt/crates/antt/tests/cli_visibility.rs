// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Who can name what, through the real file system, the built binary and the cache (docs/packaging.md §1, §2.2, §4.3a):
//! what the in-process tests (`antt-elab`'s `tests/visibility.rs`) do not reach. A verdict rests on
//! the `mod` lines above the modules that a file names, which are no part of any cached file: they are read in every
//! run.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

/// A project of one library `l` in a fresh folder, with a cache directory of its own beside it.
struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str, files: &[(&str, &str)]) -> Scratch {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-cli-visibility-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let it = Scratch(dir);
        it.write("antt-project.json", r#"{"name": "l"}"#);
        for (file, text) in files {
            it.write(&format!("src/{file}"), text);
        }
        it
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder is made");
        std::fs::write(path, text).expect("a file is written");
    }

    /// `antt <args> <path>`: the exit status, and what it printed on both streams.
    fn antt(&self, args: &[&str], path: &str) -> (Option<i32>, String) {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .args(args)
            .arg(self.0.join(path))
            .output()
            .expect("antt runs");
        let said = [out.stdout, out.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
        (out.status.code(), said.concat())
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(Path::new(&self.0));
    }
}

const T: &str = "pub data T : Type 0 where\n  t : T\n";

/// A row that denotes a built-in module is read back from the cache.
#[test]
fn a_built_in_module_passed_on_is_read_back() {
    let s = Scratch::new(
        "built-in",
        &[
            ("Lib.antt", "pub mod A\npub mod B\n"),
            ("A.antt", "pub use Prim.Axiom\npub x : Type 1\nx = Type 0\n"),
            (
                "B.antt",
                "from l.A use x, Axiom.Lem\nuse l.A\ny : Type 1\ny = x\nz : Type 1\nz = A.Axiom.Lem {0}\n",
            ),
        ],
    );
    let (code, said) = s.antt(&["check", "-j", "4", "--no-cache"], "");
    assert_eq!(code, Some(0), "{said}");
    for run in ["cold", "warm", "warm again"] {
        let (code, said) = s.antt(&["check"], "");
        assert_eq!(code, Some(0), "{run}: {said}");
        assert_eq!(
            said.contains("3 unchanged, loaded from the cache"),
            run != "cold",
            "{run}: {said}"
        );
    }
}

/// The cache holds nothing about the tree. A `pub mod` line that loses its `pub`, and a `mod` line that goes, are seen by a
/// warm run, though the texts of those who are then refused have not moved.
#[test]
fn a_warm_run_reads_the_tree_anew() {
    let files = [
        ("Lib.antt", "pub mod A\npub mod User\n"),
        ("A.antt", "pub mod In\npub mod Face\n"),
        ("A/In.antt", T),
        ("A/Face.antt", "pub use l.A.In as I\n"),
        (
            "User.antt",
            "from l.A.In use T\nfrom l.A.Face.I use t\nx : T\nx = t\n",
        ),
    ];
    let s = Scratch::new("tree", &files);
    for _ in 0..2 {
        let (code, said) = s.antt(&["check"], "");
        assert_eq!(code, Some(0), "{said}");
    }
    // `In` becomes private to `l.A`: the outsider cannot name it, and the sibling cannot pass it on
    s.write("src/A.antt", "mod In\npub mod Face\n");
    let (code, said) = s.antt(&["check"], "");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("is private to `l.A` and the modules below it: to be named from `l.User` it wants `pub mod In` in `l.A`"), "{said}");
    assert!(said.contains("module `l.A.In` is private to `l.A` and the modules below it, so `pub use` cannot pass it on"), "{said}");
    // the line goes: the file is no module
    s.write("src/A.antt", "pub mod Face\n");
    let (code, said) = s.antt(&["check"], "");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("In.antt: no `mod` line names this file, so it is no module: add `mod In` (or `pub mod In`) to the header of module `l.A`"), "{said}");
    // and by itself it is not checked
    let (code, said) = s.antt(&["check"], "src/A/In.antt");
    assert_eq!(code, Some(2), "{said}");
    assert!(said.contains("no `mod` line names this file"), "{said}");
