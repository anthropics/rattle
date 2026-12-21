// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is spelled like a path and is none (a projection from a variable that is spelled like a library, or like `Prim`), through the program
//! `antt`: it ties a file to no native extension, and a check on several threads says what a check on one says.
//! Each text is held to a control, the same text with the variable renamed.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A project's folder, removed on drop.
struct Dir(PathBuf);

impl Dir {
    fn new(tag: &str, files: &[(&str, &str)]) -> Dir {
        let dir = std::env::temp_dir().join(format!("antt-seeming-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let dir = Dir(dir);
        for (file, text) in files {
            dir.write(file, text);
        }
        dir
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        std::fs::write(path, text).expect("written");
    }

    /// `antt` run in the folder over the cache `cache`, a folder in it: the exit code, and all that it printed.
    fn antt(&self, cache: &str, args: &[&str]) -> (Option<i32>, String) {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join(cache))
            .args(args)
            .current_dir(&self.0)
            .output()
            .expect("antt runs");
        let printed = [&out.stdout, &out.stderr].map(|bytes| String::from_utf8_lossy(bytes));
        (out.status.code(), printed.concat())
    }

    /// The checked files in the cache `cache`, by file name.
    fn checked_files(&self, cache: &str) -> BTreeMap<String, Vec<u8>> {
        fn walk(dir: &Path, out: &mut BTreeMap<String, Vec<u8>>) {
            for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
                let path = entry.path();
                if path.is_dir() {
                    walk(&path, out);
                } else if path.extension().is_some_and(|x| x == "oantt") {
                    let name = path.file_name().expect("a name").to_string_lossy();
                    out.insert(name.into_owned(), std::fs::read(&path).expect("read"));
                }
            }
        }
        let mut out = BTreeMap::new();
        walk(&self.0.join(cache), &mut out);
        out
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The lines of a checked file that begin with `--@ key`.
fn lines(file: &[u8], key: &str) -> Vec<String> {
    (String::from_utf8_lossy(file).lines())
        .filter(|line| line.strip_prefix("--@ ").and_then(|l| l.split(' ').next()) == Some(key))
        .map(str::to_string)
        .collect()
}

/// Under a variable `Prim`, `Prim.Native.Nat` is two projections. The file says nothing of the extension `nat`, and a run without the extension takes
/// it from the cache, as it takes the control.
#[test]
fn a_projection_that_is_spelled_like_an_extensions_module_leans_on_no_extension() {
    let project = |key: &str| format!(r#"{{"name":"lib"{key}}}"#);
    let told = |variable: &str| {
        let text = format!(
            "pub record Inner : Type 1 where\n  pub Nat : Type 0\n\npub record Outer : Type 2 where\n  pub Native : Inner\n\n\
             abbrev pub get : Outer → Type 0\nget {variable} = {variable}.Native.Nat\n"
        );
        let dir = Dir::new(
            &format!("native-{variable}"),
            &[("src/Lib.antt", "pub mod D\n"), ("src/D.antt", &text)],
        );
        dir.write(
            "antt-project.json",
            &project(r#", "native-extensions": ["nat"]"#),
        );
        let mut told = vec![
            dir.antt("cache", &["check", "."]),
            dir.antt("cache", &["check", "."]),
        ];
        let files = dir.checked_files("cache");
        let d = files
            .iter()
            .find(|(name, _)| name.ends_with("D.oantt"))
            .expect("D's file");
        let natives = lines(d.1, "natives");
        dir.write("antt-project.json", &project(""));
        for args in [
            &["check", "."][..],
            &["check", "-j", "2", "."],
            &["check", "src/D.antt"],
            &["check", "--no-cache", "."],
        ] {
            told.push(dir.antt("cache", args));
        }
        (told, natives)
    };
    let control = told("p");
