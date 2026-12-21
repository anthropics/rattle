






















                "{ask:?}: {err}"
                "{ask}: {err}"
                err.starts_with("antt: ") && err.contains(why),
                err.starts_with(&top) && err.lines().count() == 1,
                false => &answer["refused"],
                true => &answer["fillings"]["stopped"],
            "{file}: 0 declaration(s) admitted, 0 rejected, 0 with holes; nothing of it was checked\n"
            &["info", "--json", "--no-cache", &at],
            &["info", "--json", "--no-cache", file][..],
            &["tokens", "--no-cache", file],
            );
            );
            .args(args)
            .current_dir(&self.0)
            .expect("antt runs");
            .join(format!("antt-no-module-{tag}-{}", std::process::id()));
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .output()
            // (asked of a whole file, `info` lists its blanks, and says what stopped it)
            assert!(
            assert!(
            assert!(said.contains(why), "{ask:?}: {said}");
            assert_eq!((code, out.as_str()), (Some(2), ""), "{ask}: {err}");
            assert_eq!(code, Some(2), "{ask:?}: {out}{err}");
            let (code, out, err) = self.antt(&[ask, "--no-cache", file, "u"]);
            let (code, out, err) = self.antt(ask);
            let answer: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
            let said = match ask[..2] == ["info", "--json"] && ask[3] == file {
            let said = said.as_str().unwrap_or_else(|| panic!("{ask:?}: {out}"));
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            };
        "A.antt",
        "it wants `mod A` (or `pub mod A`) in the header of module `l`",
        "lies in none of its libraries' `src/` directories",
        "src/A.antt",
        "{out}"
        (
        )
        );
        .arg(dir.0.join("pipe/antt-project.json"))
        .expect("mkfifo runs");
        .status()
        // (a long error goes on in indented lines)
        // the editor's questions: the analysis could not begin
        ] {
        assert!(out.starts_with(&top) && out.contains(why), "{out}");
        assert!(said.contains(why), "{said}");
        assert_eq!(code, Some(2), "{err}");
        assert_eq!(code, Some(2), "{out}{err}");
        assert_eq!(err, summary);
        assert_eq!(errors.count(), 1, "one error:\n{out}");
        assert_eq!(report["declarations"], serde_json::json!([]));
        assert_eq!(report["module"], serde_json::Value::Null);
        assert_eq!(report["stopped"]["kind"], "NoModule");
        assert_eq!(report["verdict"], "no-module");
        Dir(dir)
        dir.is_no_module("A.antt", "A.antt has no project file");
        dir.is_no_module(&format!("{inner}/A.antt"), why);
        dir.write("A.antt", text);
        dir.write(&format!("{inner}/A.antt"), TEXT);
        for ask in [
        for ask in ["nf", "type"] {
        let (code, out, err) = self.antt(&["check", "--no-cache", file]);
        let (code, out, err) = self.antt(&["report", "--no-cache", file]);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let at = format!("{file}:1:1");
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let errors = out.lines().filter(|line| !line.starts_with("  "));
        let out = Command::new(common::antt_program())
        let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
        let said = report["stopped"]["message"].as_str().expect("a message");
        let summary = format!(
        let top = format!("{file}:1:1: NoModule: ");
        let why = "antt-project.json: cannot read the project file: ";
        out.contains("call it `Lib.antt`") && out.contains(recipe),
        std::fs::create_dir_all(dir.0.join(folder)).expect("a directory");
        std::fs::create_dir_all(dir.0.join(inner)).expect("a directory");
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        std::fs::write(self.0.join(file), text).expect("a file");
        }
        }
    #[expect(clippy::mem_forget, reason = "`dir` removes this folder with the rest")]
    );
    );
    );
    // (in the library, named by the root, it is a module)
    // (the library has no root file yet)
    // (to read a pipe would wait for ever)
    // the recipe, as the message gives it
    /// `antt <args>` in the directory: its exit status, what it printed, what it said.
    /// `file` is refused by every command that checks a file, with the one error, whose message holds `why`.
    assert!(
    assert!(err.contains("Lib.antt: 1 declaration(s) admitted"), "{err}");
    assert!(err.contains("note: 1 module(s) that its `mod`"), "{err}");
    assert!(made.success());
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(out.matches("rename or move the file").count(), 1, "{out}");
    assert_eq!(report["module"], "l.A");
    assert_eq!(report["module"], "l.A");
    assert_eq!(report["module"], "scratch");
    dir.is_no_module(
    dir.is_no_module(
    dir.is_no_module("A.antt", "A.antt has no project file");
    dir.is_no_module("A.antt", "antt-project.json: not valid JSON");
    dir.is_no_module("A.antt", why);
    dir.is_no_module("src/A.antt", "1:6: Parse: `;` cannot continue");
    dir.is_no_module("src/A.antt", "no `mod` line names this file");
    dir.is_no_module("src/A.antt", "the header of module `l`");
    dir.is_no_module("src/A.antt", add);
    dir.is_no_module("src/Prim.antt", "which is not a usable module name");
    dir.is_no_module("src/Vec.old.antt", why);
    dir.write("A.antt", TEXT);
    dir.write("A.antt", TEXT);
    dir.write("A.antt", TEXT);
    dir.write("A.antt", TEXT);
    dir.write("antt-project.json", "{ not json");
    dir.write("antt-project.json", ONE_LIBRARY);
    dir.write("antt-project.json", ONE_LIBRARY);
    dir.write("antt-project.json", ONE_LIBRARY);
    dir.write("antt-project.json", ONE_LIBRARY);
    dir.write("antt-project.json", r#"{"name": "outer", "src": "."}"#);
    dir.write("antt-project.json", recipe);
    dir.write("Lib.antt", TEXT);
    dir.write("lone/A.antt", TEXT);
    dir.write("p/antt-project.json", ONE_LIBRARY);
    dir.write("p/antt-project.json", r#"{"name": "p", "src": "."}"#);
    dir.write("p/src/A.antt", TEXT);
    dir.write("p/src/Lib.antt", "mod A\n");
    dir.write("src/A.antt", &format!("pub {TEXT}"));
    dir.write("src/A.antt", TEXT);
    dir.write("src/A.antt", TEXT);
    dir.write("src/B.antt", "b : nothing\n");
    dir.write("src/l.antt", TEXT);
    dir.write("src/Lib.antt", "");
    dir.write("src/Lib.antt", "mod A;\n");
    dir.write("src/Lib.antt", "mod A\n");
    dir.write("src/Lib.antt", "mod A\n");
    dir.write("src/Lib.antt", "mod A\npub mod B\npub from A use U\n");
    dir.write("src/Prim.antt", TEXT);
    dir.write("src/Vec.old.antt", TEXT);
    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
    fn drop(&mut self) {
    fn is_no_module(&self, file: &str, why: &str) {
    fn new(tag: &str) -> Dir {
    fn write(&self, file: &str, text: &str) {
    for folder in ["p", "lone"] {
    for inner in ["folder", "dangling", "pipe"] {
    for inner in ["folder", "dangling", "pipe"] {
    for text in ["", "f : → →\n", "f : \u{202E}U\n", "use Nowhere\n"] {
    inside.is_no_module("../lone/A.antt", "../lone/A.antt has no project file");
    let (_, out, _) = dir.antt(&["check", "--no-cache", "A.antt"]);
    let (_, out, _) = dir.antt(&["check", "--no-cache", "src/l.antt"]);
    let (code, _, err) = dir.antt(&["check", "--no-cache", "Lib.antt"]);
    let (code, _, err) = dir.antt(&["check", "--no-cache", "src/A.antt"]);
    let (code, _, err) = dir.antt(&["check", "--no-cache", "src/Lib.antt"]);
    let (code, _, err) = dir.antt(&["fmt", "--check", "A.antt"]);
    let (code, out, err) = dir.antt(&["report", "--no-cache", "alias/A.antt"]);
    let (code, out, err) = dir.antt(&["report", "--no-cache", "Lib.antt"]);
    let (code, out, err) = dir.antt(&["report", "--no-cache", "src/A.antt"]);
    let add = "add `mod A` (or `pub mod A`) to the header of module `l`";
    let dir = Dir::new("broken");
    let dir = Dir::new("children");
    let dir = Dir::new("link");
    let dir = Dir::new("no-file");
    let dir = Dir::new("none");
    let dir = Dir::new("outside");
    let dir = Dir::new("prim");
    let dir = Dir::new("text");
    let dir = Dir::new("text-alone");
    let dir = Dir::new("unlisted");
    let dir = Dir::new("up");
    let inside = Dir(dir.0.join("p"));
    let made = Command::new("mkfifo")
    let nowhere = dir.0.join("nowhere");
    let recipe = r#"{"name": "scratch", "src": "."}"#;
    let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
    let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
    let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
    let why = "A.antt was not checked: ";
    let why = "lies under library `l`'s `src/`, but its path there is no module name";
    std::fs::create_dir_all(dir.0.join("folder/antt-project.json")).expect("a directory");
    std::fs::create_dir_all(dir.0.join("p/src")).expect("a directory");
    std::mem::forget(inside);
    std::os::unix::fs::symlink(dir.0.join("p/src"), dir.0.join("alias")).expect("a link");
    std::os::unix::fs::symlink(nowhere, dir.0.join("dangling/antt-project.json")).expect("a link");
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[cfg(unix)]
#[cfg(unix)]
#[test]
#[test]
#[test]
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
//! A file that is no module of a library is not checked (docs/packaging.md §2.2): nothing of it
//! being a file that no `mod` line names, through the commands that check a file; and the recipe
//! is elaborated, one error of kind `NoModule` stands at its top, and the exit status is 2. The five cases, the fifth
//! that makes a scratch file a module.
/// (The temporary folder must itself stand under no project file: the first assertion would fail if it did.)
/// `antt fmt` reads the text alone.
/// A file of `mod` and `use` lines alone is told how many of its modules the check left unread.
/// A file reached through a link to a folder is the module that it is in the real folder.
/// A folder that the rest of a path leaves again by a `..` does not stand above it: the one that the command runs in.
/// A fresh directory, removed on drop.
/// line to add, and the module whose header wants it.
/// So was this one.
/// The fifth case: a file in a library's `src` to which no chain of `mod` lines leads from the root. The refusal gives the
/// The text is not read for faults of its own: one that does not parse, or does not even lex, is told the same.
/// Well typed, so that a check that elaborated it would accept it.
/// Whatever bears the project file's name is the project file: it is not passed over for one further up.
const ONE_LIBRARY: &str = r#"{"name": "l"}"#;
const TEXT: &str = "data U : Type 0 where\n  u : U\n";
fn a_file_beside_a_project_file_that_cannot_be_read_is_not_checked() {
fn a_file_in_none_of_its_projects_libraries_is_not_checked() {
fn a_file_of_mod_lines_says_what_was_not_checked() {
fn a_file_reached_through_a_link_to_its_folder_is_the_same_module() {
fn a_file_that_no_mod_line_names_is_not_checked() {
fn a_file_whose_place_gives_it_no_usable_name_is_not_checked() {
fn a_file_with_no_project_file_above_it_is_not_checked_and_is_told_the_recipe() {
fn a_path_that_goes_up_and_down_again_is_not_governed_by_the_folder_it_left() {
fn a_project_file_that_is_no_regular_file_cannot_be_read() {
fn fmt_asks_for_no_project_file() {
fn what_the_text_holds_makes_no_difference() {
impl Dir {
impl Drop for Dir {
mod common;
struct Dir(PathBuf);
use std::path::PathBuf;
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
}
}
