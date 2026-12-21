// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A library's `src` may lie outside its project's folder, `"src": "../gen/l"`. Then no project file stands above its files, and antt finds their project from the working directory: the
//! nearest project file there or above it, if one of its libraries holds the file. Through every command that takes a FILE.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

/// `logic/antt-project.json` lists the library `l` at `../gen/l`, beside the project's folder and not below it. `gen/l` has the root module, a child, and a child of that in a folder.
struct Tree(PathBuf);

const PROJECT: &str = r#"{"name": "l", "src": "../gen/l"}"#;
const ROOT: &str =
    "pub mod proofs\n\npub data U : Type 0 where\n  u : U\n\nabbrev pub one : U\none = u\n";
const PROOFS: &str = "pub mod f\n";
const PROOF: &str = "from l use U\n\nabbrev pub p : U → U\np x = x\n";

impl Tree {
    fn new(tag: &str) -> Tree {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-project-of-cwd-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let tree = Tree(dir);
        tree.write("logic/antt-project.json", PROJECT);
        tree.write("logic/notes/keep.txt", "");
        tree.write("elsewhere/keep.txt", "");
        tree.write("gen/l/Lib.antt", ROOT);
        tree.write("gen/l/proofs.antt", PROOFS);
        tree.write("gen/l/proofs/f.antt", PROOF);
        tree
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
    }

    /// `antt <args>` in the folder `from` of the tree: its exit status, what it printed, what it said.
    fn antt(&self, from: &str, args: &[&str]) -> (Option<i32>, String, String) {
        let out = Command::new(common::antt_program())
            .current_dir(self.0.join(from))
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

impl Drop for Tree {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Every command that takes a FILE, on `file`, which declares `name`.
fn commands<'a>(file: &'a str, at: &'a str, name: &'a str) -> Vec<Vec<&'a str>> {
    vec![
        vec!["check", "--no-cache", file],
        vec!["check", "--no-cache", "-j", "2", file],
        vec!["report", "--no-cache", file],
        vec!["print", "--no-cache", file],
        vec!["nf", "--no-cache", file, name],
        vec!["type", "--no-cache", file, name],
        vec!["info", "--no-cache", file],
        vec!["info", "--json", "--no-cache", at],
        vec!["tokens", "--no-cache", file],
    ]
}

/// What antt says where it finds no project for a file, after the recipe for a scratch file: what to do about such a library's file, and both places that it searched.
const BOTH_PLACES: &str = "For a file of a library whose `src` lies outside its project's folder: run antt from inside that folder. (No `antt-project.json` stands in the file's folder or in any folder above it, and the nearest one in or above the working directory, if there is one, has no library whose `src` holds the file.)";

/// From the project's own folder, a relative FILE that begins with `../`.
#[test]
fn from_the_projects_folder_a_file_beside_it_is_a_module_of_its_library() {
    let tree = Tree::new("beside");
    for (file, name, place, module) in [
        ("../gen/l/proofs/f.antt", "p", "3:12", "l.proofs.f"),
        ("../gen/l/Lib.antt", "one", "3:10", "l"),
    ] {
        let at = format!("{file}:{place}");
        for args in commands(file, &at, name) {
            let (code, out, err) = tree.antt("logic", &args);
            assert_eq!(code, Some(0), "{args:?}:\n{out}{err}");
            assert!(
                !out.contains("NoModule") && !err.contains("no project file"),
                "{args:?}:\n{out}{err}"
            );
        }
        let (_, out, _) = tree.antt("logic", &["report", "--no-cache", file]);
        let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
        assert_eq!(
            (&report["verdict"], &report["module"]),
            (&"accepted".into(), &module.into()),
            "{file}"
        );
    }
}

/// From a folder below the project's; and by an absolute path.
#[test]
fn from_below_the_projects_folder_and_by_an_absolute_path() {
    let tree = Tree::new("below");
    let absolute = tree.0.join("gen/l/proofs/f.antt").display().to_string();
    for (from, file) in [
        ("logic/notes", "../../gen/l/proofs/f.antt"),
        ("logic", absolute.as_str()),
        ("logic/notes", absolute.as_str()),
