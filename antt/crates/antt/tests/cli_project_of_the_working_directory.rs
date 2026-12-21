


















                !out.contains("NoModule") && !err.contains("no project file"),
                "from {from}: {args:?}:\n{out}{err}"
                "{args:?}:\n{out}{err}"
                && out.contains("lies in none of its libraries"),
                out.contains(BOTH_PLACES) || err.contains(BOTH_PLACES),
            "{command}:\n{out}{err}"
            "{file}"
            "{file}: {out}{err}"
            (&"accepted".into(), &module.into()),
            (&report["verdict"], &report["module"]),
            );
            );
            .args(args)
            .current_dir(self.0.join(from))
            .expect("antt runs");
            .join(format!("antt-project-of-cwd-{tag}-{}", std::process::id()));
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .output()
            assert!(
            assert!(
            assert_eq!(code, Some(0), "from {from}: {args:?}:\n{out}{err}");
            assert_eq!(code, Some(0), "{args:?}:\n{out}{err}");
            assert_eq!(code, Some(2), "from {from}: {args:?}:\n{out}{err}");
            err.contains("in this folder or in a folder above it, and the nearest one in or above the working directory, if there is one, has no library whose `src` holds this folder"),
            let (code, out, err) = tree.antt("logic", &args);
            let (code, out, err) = tree.antt(from, &args);
            let (code, out, err) = tree.antt(from, &args);
            out.contains("is governed by the project file")
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
        "../elsewhere/linked/Lib.antt",
        "../gen/l/Lib.antt",
        "logic/inner",
        "logic/inner/antt-project.json",
        "{out}{err}"
        "{out}{err}"
        #[cfg(unix)]
        &["check", "--no-cache", "../../gen/l/Lib.antt"],
        (
        (".", "gen/l/proofs/f.antt"),
        ("../gen/l/Lib.antt", "one", "3:10", "l"),
        ("../gen/l/proofs/f.antt", "p", "3:12", "l.proofs.f"),
        ("elsewhere", "../gen/l/proofs/f.antt"),
        ("gen/l", "proofs/f.antt"),
        ("logic", absolute.as_str()),
        ("logic/notes", "../../gen/l/proofs/f.antt"),
        ("logic/notes", absolute.as_str()),
        )
        );
        );
        );
        assert!(
        assert!(
        assert_eq!(
        assert_eq!(code, Some(0), "{command}:\n{out}{err}");
        assert_eq!(code, Some(2), "{command}:\n{out}{err}");
        assert_eq!(code, Some(2), "{file}: {out}{err}");
        err.contains("the nearest one in or above the working directory"),
        for args in commands(file, &at, "p") {
        for args in commands(file, &at, "p") {
        for args in commands(file, &at, name) {
        let (_, out, _) = tree.antt("logic", &["report", "--no-cache", file]);
        let (code, out, err) = tree.antt("elsewhere", &[command, "--no-cache", "../gen/l"]);
        let (code, out, err) = tree.antt("logic", &["check", "--no-cache", file]);
        let (code, out, err) = tree.antt("logic", &[command, "--no-cache", "../gen/l"]);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let at = format!("{file}:1:1");
        let at = format!("{file}:3:12");
        let at = format!("{file}:{place}");
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let out = Command::new(common::antt_program())
        let path = self.0.join(file);
        let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
        let tree = Tree(dir);
        out.contains("was not checked: ") && out.contains(&project.display().to_string()),
        r#"{"name": "i", "src": "."}"#,
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
        tree
        tree.write("elsewhere/keep.txt", "");
        tree.write("gen/l/Lib.antt", ROOT);
        tree.write("gen/l/proofs.antt", PROOFS);
        tree.write("gen/l/proofs/f.antt", PROOF);
        tree.write("logic/antt-project.json", PROJECT);
        tree.write("logic/notes/keep.txt", "");
        vec!["check", "--no-cache", "-j", "2", file],
        vec!["check", "--no-cache", file],
        vec!["info", "--json", "--no-cache", at],
        vec!["info", "--no-cache", file],
        vec!["nf", "--no-cache", file, name],
        vec!["print", "--no-cache", file],
        vec!["report", "--no-cache", file],
        vec!["tokens", "--no-cache", file],
        vec!["type", "--no-cache", file, name],
        }
        }
        }
    "pub mod proofs\n\npub data U : Type 0 where\n  u : U\n\nabbrev pub one : U\none = u\n";
    #[cfg(unix)]
    );
    );
    );
    );
    /// `antt <args>` in the folder `from` of the tree: its exit status, what it printed, what it said.
    ]
    ] {
    ] {
    ] {
    ] {
    assert!(
    assert!(
    assert!(out.contains(BOTH_PLACES), "{out}{err}");
    assert!(out.contains(BOTH_PLACES), "{out}{err}");
    assert_eq!(code, Some(2), "{out}{err}");
    assert_eq!(code, Some(2), "{out}{err}");
    assert_eq!(code, Some(2), "{out}{err}");
    assert_eq!(code, Some(2), "{out}{err}");
    fn antt(&self, from: &str, args: &[&str]) -> (Option<i32>, String, String) {
    fn drop(&mut self) {
    fn new(tag: &str) -> Tree {
    fn write(&self, file: &str, text: &str) {
    for (file, name, place, module) in [
    for (from, file) in [
    for (from, file) in [
    for command in ["check", "report"] {
    for file in [
    let (code, out, err) = tree.antt(
    let (code, out, err) = tree.antt("logic", &["check", "--no-cache", "../gen/l/Lib.antt"]);
    let (code, out, err) = tree.antt("logic", &["check", "--no-cache", "../gen/other/Lib.antt"]);
    let (code, out, err) = tree.antt("logic/inner", &["check", "--no-cache", "../../gen/l"]);
    let absolute = tree.0.join("gen/l/proofs/f.antt").display().to_string();
    let project = Path::new("logic").join("antt-project.json");
    let tree = Tree::new("below");
    let tree = Tree::new("beside");
    let tree = Tree::new("elsewhere");
    let tree = Tree::new("first");
    let tree = Tree::new("nearest");
    let tree = Tree::new("root");
    let tree = Tree::new("unheld");
    let tree = Tree::new("unread");
    std::os::unix::fs::symlink("../gen/l", tree.0.join("elsewhere/linked")).expect("a link");
    tree.write(
    tree.write("gen/antt-project.json", r#"{"name": "m", "src": "m"}"#);
    tree.write("gen/m/Lib.antt", "");
    tree.write("gen/other/Lib.antt", ROOT);
    tree.write("logic/antt-project.json", "{");
    tree.write("logic/inner/Lib.antt", "");
    vec![
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A library's `src` may lie outside its project's folder, `"src": "../gen/l"`. Then no project file stands above its files, and antt finds their project from the working directory: the
//! nearest project file there or above it, if one of its libraries holds the file. Through every command that takes a FILE.
/// `antt check DIR` and `antt report DIR` with the library's source root as DIR: that library, from the project's folder; from elsewhere exit 2, with both places named.
/// `logic/antt-project.json` lists the library `l` at `../gen/l`, beside the project's folder and not below it. `gen/l` has the root module, a child, and a child of that in a folder.
/// A project file above the FILE goes first, as ever: here it lists no library that holds the file, and the file is told so, though the working directory's project holds it. So too
/// A project file in the working directory that cannot be read is said, and not passed over: antt cannot tell whether the file is its concern.
/// Every command that takes a FILE, on `file`, which declares `name`.
/// From a folder below the project's; and by an absolute path.
/// From anywhere else nothing says which project the file belongs to: exit 2, as before, and the words name both places.
/// From the project's own folder, a relative FILE that begins with `../`.
/// Of the project files in and above the working directory the NEAREST alone is asked: from a project's folder that lies inside another's, what the outer one holds is no module. The
/// The working directory's project counts only for what its own libraries hold.
/// What antt says where it finds no project for a file, after the recipe for a scratch file: what to do about such a library's file, and both places that it searched.
/// where it stands above the folder that the file really lies in, and the path leads there through a link.
/// words say so.
const BOTH_PLACES: &str = "For a file of a library whose `src` lies outside its project's folder: run antt from inside that folder. (No `antt-project.json` stands in the file's folder or in any folder above it, and the nearest one in or above the working directory, if there is one, has no library whose `src` holds the file.)";
const PROJECT: &str = r#"{"name": "l", "src": "../gen/l"}"#;
const PROOF: &str = "from l use U\n\nabbrev pub p : U → U\np x = x\n";
const PROOFS: &str = "pub mod f\n";
const ROOT: &str =
fn a_file_that_no_library_of_the_working_directorys_project_holds_is_no_module() {
fn a_project_file_above_the_file_goes_first() {
fn a_project_file_of_the_working_directory_that_cannot_be_read_is_said() {
fn commands<'a>(file: &'a str, at: &'a str, name: &'a str) -> Vec<Vec<&'a str>> {
fn from_below_the_projects_folder_and_by_an_absolute_path() {
fn from_elsewhere_the_file_is_no_module_and_both_places_are_named() {
fn from_the_projects_folder_a_file_beside_it_is_a_module_of_its_library() {
fn of_the_project_files_above_the_working_directory_the_nearest_alone_is_asked() {
fn the_source_root_of_such_a_library_can_be_given_as_the_folder() {
impl Drop for Tree {
impl Tree {
mod common;
struct Tree(PathBuf);
use std::path::{Path, PathBuf};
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
}
