// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt check DIR` with DIR the source root of one library of a project: that library's modules are checked, with what they reach of
//! the others, and no more. Through the built binary and the file system.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A project of two libraries in a fresh folder. `app` uses one module of `base`. The other module of `base`, which `app` does not
/// reach, is ill typed.
fn project(tag: &str) -> PathBuf {
    let root = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-one-library-{tag}-{}", common::unique()));
    let write = |file: &str, text: &str| {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
    };
    write(
        "antt-project.json",
        r#"{"name": "app", "src": "app/src", "mounts": {"base": "base"}}"#,
    );
    write("base/antt-project.json", r#"{"name": "base"}"#);
    // (a second project, which mounts one whose sources lie outside its folder)
    write(
        "inner/antt-project.json",
        r#"{"name": "near", "mounts": {"far": "far"}}"#,
    );
    write(
        "inner/far/antt-project.json",
        r#"{"name": "far", "src": "/antt-test-no-such-folder/src"}"#,
    );
    write("inner/src/Lib.antt", "");
    write("inner/notes/readme.txt", "no module\n");
    write("base/src/Lib.antt", "pub mod Used\npub mod Broken\n");
    write(
        "base/src/Used.antt",
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n",
    );
    write(
        "base/src/Broken.antt",
        "from base.Used use N, z\n\npub wrong : N\nwrong = Type 0\n",
    );
    write("app/src/Lib.antt", "pub mod Main\n");
    write(
        "app/src/Main.antt",
        "from base.Used use N, z, s\n\npub one : N\none = s z\n",
    );
    write("app/notes/readme.txt", "no module\n");
    root
}

fn check(dir: &Path) -> (Option<i32>, String) {
    let o: Output = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-one-library")
        .arg("check")
        .arg("--no-cache")
        .arg(dir)
        .output()
        .expect("antt runs");
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (o.status.code(), said)
}

#[test]
fn a_librarys_source_root_means_that_library() {
    let root = project("roots");
    // the whole project: the ill-typed module is met
    let (code, said) = check(&root);
    assert_eq!(code, Some(1), "{said}");
    // (at its fourth line, the ill-typed body: its `use` line is read)
    assert!(said.contains("Broken.antt:4:"), "{said}");
    // `app` alone: its module, and of `base` what that reaches
    let (code, said) = check(&root.join("app/src"));
    assert_eq!(code, Some(0), "{said}");
    assert!(
        said.contains("Main.antt") && !said.contains("Broken"),
        "{said}"
    );
    // `base` alone
    let (code, said) = check(&root.join("base/src"));
