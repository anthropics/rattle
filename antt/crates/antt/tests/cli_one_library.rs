








                && said.contains("`app` (")
                && said.contains("`base` ("),
            "{dir}: {said}"
            said.contains("is neither a project's folder (it holds no antt-project.json) nor the source root of a library")
        "antt-project.json",
        "app/src/Main.antt",
        "base/src/Broken.antt",
        "base/src/Used.antt",
        "from base.Used use N, z, s\n\npub one : N\none = s ?\n",
        "from base.Used use N, z, s\n\npub one : N\none = s z\n",
        "from base.Used use N, z\n\npub wrong : N\nwrong = Type 0\n",
        "inner/antt-project.json",
        "inner/far/antt-project.json",
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n",
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{}{}",
        (said.lines().find(|l| l.contains(": library `app`: "))).expect("the library's line");
        );
        .arg("--no-cache")
        .arg("check")
        .arg(dir)
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-one-library")
        .expect("antt runs");
        .join(format!("antt-test-one-library-{tag}-{}", common::unique()));
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .output()
        ["Sub.antt", "Kid.antt", "Used.antt", "Broken", "Lib.antt"].map(|it| said.contains(it));
        assert!(
        assert_eq!(code, Some(2), "{dir}: {said}");
        assert_eq!(said.lines().count(), 1, "{dir}: {said}");
        let (code, said) = check(&root.join(dir));
        let at = root.join("base/src").join(file);
        let path = root.join(file);
        r#"{"name": "app", "src": "app/src", "mounts": {"base": "base"}}"#,
        r#"{"name": "far", "src": "/antt-test-no-such-folder/src"}"#,
        r#"{"name": "near", "mounts": {"far": "far"}}"#,
        root.join("app/src/Main.antt"),
        said.contains("/: there is no antt-project.json in this folder or in a folder above it"),
        said.contains("`near` (") && !said.contains("`far`"),
        said.contains("Broken.antt") && !said.contains("Main.antt"),
        said.contains("Main.antt") && !said.contains("Broken"),
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a folder");
        std::fs::write(at, text).expect("written");
        std::fs::write(path, text).expect("a file");
        String::from_utf8_lossy(&o.stderr)
        String::from_utf8_lossy(&o.stdout),
    (o.status.code(), said)
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .expect("a file");
    // (a second project, which mounts one whose sources lie outside its folder)
    // (at its fourth line, the ill-typed body: its `use` line is read)
    // (written with a dot and a slash at its end, it is the same folder)
    // `app` alone: its module, and of `base` what that reaches
    // `base` alone
    // the whole project: the ill-typed module is met
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!said.contains(pointer), "{said}");
    assert!(code == Some(1) && said.contains("Stray.antt"), "{said}");
    assert!(line.ends_with(pointer), "{said}");
    assert!(said.contains("Broken.antt:4:"), "{said}");
    assert_eq!(code, Some(0), "{said}");
    assert_eq!(code, Some(0), "{said}");
    assert_eq!(code, Some(0), "{said}");
    assert_eq!(code, Some(1), "{said}");
    assert_eq!(code, Some(1), "{said}");
    assert_eq!(code, Some(1), "{said}");
    assert_eq!(code, Some(2), "{said}");
    assert_eq!(code, Some(2), "{said}");
    assert_eq!(code, Some(2), "{said}");
    assert_eq!(met, [true, true, true, false, false], "{said}");
    for dir in ["app", "app/notes"] {
    let (_, said) = check(&root.join("app/src"));
    let (code, said) = check(&root);
    let (code, said) = check(&root.join("app/./src/"));
    let (code, said) = check(&root.join("app/src"));
    let (code, said) = check(&root.join("app/src"));
    let (code, said) = check(&root.join("base/src"));
    let (code, said) = check(&root.join("base/src/Sub"));
    let (code, said) = check(&root.join("base/src/Sub"));
    let (code, said) = check(&root.join("base/src/Subway"));
    let (code, said) = check(&root.join("inner/notes"));
    let (code, said) = check(Path::new("/"));
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&root);
    let line =
    let met =
    let o: Output = Command::new(common::antt_program())
    let pointer = "; to see the goals: `--goals`, or `antt check --allow-holes` on a module's file";
    let root = option_env!("CARGO_TARGET_TMPDIR")
    let root = project("below");
    let root = project("goals");
    let root = project("others");
    let root = project("roots");
    let said = format!(
    let write = |file: &str, text: &str| {
    let write = |file: &str, text: &str| {
    root
    std::fs::write(
    write(
    write(
    write(
    write(
    write(
    write(
    write("app/notes/readme.txt", "no module\n");
    write("app/src/Lib.antt", "pub mod Main\n");
    write("base/antt-project.json", r#"{"name": "base"}"#);
    write("base/src/Lib.antt", "pub mod Used\npub mod Broken\n");
    write("inner/notes/readme.txt", "no module\n");
    write("inner/src/Lib.antt", "");
    write("Lib.antt", "pub mod Used\npub mod Broken\npub mod Sub\n");
    write("Sub.antt", "mod Kid\n");
    write("Sub/Kid.antt", "from base.Used use N, z\n\nk : N\nk = z\n");
    write("Sub/Stray.antt", "");
    write("Subway/notes.txt", "no module\n");
    }
    };
    };
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt check DIR` with DIR the source root of one library of a project: that library's modules are checked, with what they reach of
//! the others, and no more. Through the built binary and the file system.
/// A check of a folder counts a module's goals and does not show them: the library's line says how to see them. It says nothing where no
/// A folder below a source root means the modules in it, and the one after which it is named, with what they reach.
/// A folder that is neither a project's folder nor a library's source root is refused, in one line that names the folders to give. It
/// A project of two libraries in a fresh folder. `app` uses one module of `base`. The other module of `base`, which `app` does not
/// module has a hole.
/// names no library that could not be given: `far` lies outside the project's folder, with no project file above it. A folder with no
/// project file above it is told that.
/// reach, is ill typed.
fn a_folder_below_a_source_root_means_its_modules() {
fn a_folders_check_says_how_to_see_a_modules_goals() {
fn a_librarys_source_root_means_that_library() {
fn any_other_folder_is_told_what_to_give() {
fn check(dir: &Path) -> (Option<i32>, String) {
fn project(tag: &str) -> PathBuf {
mod common;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
}
}
}
}
}
}
