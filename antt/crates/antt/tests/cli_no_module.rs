// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A file that is no module of a library is not checked (docs/packaging.md §2.2): nothing of it
//! is elaborated, one error of kind `NoModule` stands at its top, and the exit status is 2. The five cases, the fifth
//! being a file that no `mod` line names, through the commands that check a file; and the recipe
//! that makes a scratch file a module.

mod common;

use std::path::PathBuf;
use std::process::Command;

/// Well typed, so that a check that elaborated it would accept it.
const TEXT: &str = "data U : Type 0 where\n  u : U\n";

/// A fresh directory, removed on drop.
struct Dir(PathBuf);

impl Dir {
    fn new(tag: &str) -> Dir {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-no-module-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        Dir(dir)
    }

    fn write(&self, file: &str, text: &str) {
        std::fs::write(self.0.join(file), text).expect("a file");
    }

    /// `antt <args>` in the directory: its exit status, what it printed, what it said.
    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
        let out = Command::new(common::antt_program())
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

    /// `file` is refused by every command that checks a file, with the one error, whose message holds `why`.
    fn is_no_module(&self, file: &str, why: &str) {
        let top = format!("{file}:1:1: NoModule: ");
        let (code, out, err) = self.antt(&["check", "--no-cache", file]);
        assert_eq!(code, Some(2), "{out}{err}");
        assert!(out.starts_with(&top) && out.contains(why), "{out}");
        // (a long error goes on in indented lines)
        let errors = out.lines().filter(|line| !line.starts_with("  "));
        assert_eq!(errors.count(), 1, "one error:\n{out}");
        let summary = format!(
            "{file}: 0 declaration(s) admitted, 0 rejected, 0 with holes; nothing of it was checked\n"
        );
        assert_eq!(err, summary);
        for ask in ["nf", "type"] {
            let (code, out, err) = self.antt(&[ask, "--no-cache", file, "u"]);
            assert_eq!((code, out.as_str()), (Some(2), ""), "{ask}: {err}");
            assert!(
                err.starts_with(&top) && err.lines().count() == 1,
                "{ask}: {err}"
            );
        }
        let (code, out, err) = self.antt(&["report", "--no-cache", file]);
        assert_eq!(code, Some(2), "{err}");
        let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
        assert_eq!(report["verdict"], "no-module");
        assert_eq!(report["module"], serde_json::Value::Null);
        assert_eq!(report["declarations"], serde_json::json!([]));
        assert_eq!(report["stopped"]["kind"], "NoModule");
        let said = report["stopped"]["message"].as_str().expect("a message");
        assert!(said.contains(why), "{said}");
        // the editor's questions: the analysis could not begin
        let at = format!("{file}:1:1");
        for ask in [
            &["info", "--json", "--no-cache", file][..],
            &["info", "--json", "--no-cache", &at],
            &["tokens", "--no-cache", file],
        ] {
            let (code, out, err) = self.antt(ask);
            assert_eq!(code, Some(2), "{ask:?}: {out}{err}");
            assert!(
                err.starts_with("antt: ") && err.contains(why),
                "{ask:?}: {err}"
            );
            let answer: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
            // (asked of a whole file, `info` lists its blanks, and says what stopped it)
            let said = match ask[..2] == ["info", "--json"] && ask[3] == file {
                true => &answer["fillings"]["stopped"],
                false => &answer["refused"],
            };
            let said = said.as_str().unwrap_or_else(|| panic!("{ask:?}: {out}"));
            assert!(said.contains(why), "{ask:?}: {said}");
        }
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const ONE_LIBRARY: &str = r#"{"name": "l"}"#;

/// (The temporary folder must itself stand under no project file: the first assertion would fail if it did.)
#[test]
fn a_file_with_no_project_file_above_it_is_not_checked_and_is_told_the_recipe() {
    let dir = Dir::new("none");
    dir.write("A.antt", TEXT);
    dir.is_no_module("A.antt", "A.antt has no project file");
    // the recipe, as the message gives it
    let (_, out, _) = dir.antt(&["check", "--no-cache", "A.antt"]);
    let recipe = r#"{"name": "scratch", "src": "."}"#;
    assert!(
        out.contains("call it `Lib.antt`") && out.contains(recipe),
        "{out}"
    );
    dir.write("Lib.antt", TEXT);
    dir.write("antt-project.json", recipe);
    let (code, _, err) = dir.antt(&["check", "--no-cache", "Lib.antt"]);
    assert_eq!(code, Some(0), "{err}");
    assert!(err.contains("Lib.antt: 1 declaration(s) admitted"), "{err}");
    let (code, out, err) = dir.antt(&["report", "--no-cache", "Lib.antt"]);
    assert_eq!(code, Some(0), "{err}");
    let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
    assert_eq!(report["module"], "scratch");
}

/// A file of `mod` and `use` lines alone is told how many of its modules the check left unread.
#[test]
fn a_file_of_mod_lines_says_what_was_not_checked() {
    let dir = Dir::new("children");
    dir.write("antt-project.json", ONE_LIBRARY);
    dir.write("src/A.antt", &format!("pub {TEXT}"));
    dir.write("src/B.antt", "b : nothing\n");
    dir.write("src/Lib.antt", "mod A\npub mod B\npub from A use U\n");
    let (code, _, err) = dir.antt(&["check", "--no-cache", "src/Lib.antt"]);
    assert_eq!(code, Some(0), "{err}");
    assert!(err.contains("note: 1 module(s) that its `mod`"), "{err}");
