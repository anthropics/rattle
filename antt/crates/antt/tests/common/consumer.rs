







                    .filter(|l| !l.contains(" 0 rejected, 0 with holes")),
                    .lines()
                    || (aside && l.starts_with("  "));
                    || l.contains(": warning: ")
                !aside
                .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
                // (a long note or warning goes on in lines that are two spaces in)
                aside = l.contains(": note: ")
                stderr
             Either {variable} names another project, or {what} has shrunk and the number in this test is out of date, \
             or antt's line for each file has changed its form and this test no longer finds those lines.",
             the copy.\n\
             To see it by hand: copy {} to a new folder, put a link `antt` to {} where its project file looks for antt, and run `{} check --no-cache .` in \
             {advice}",
            "All is admitted, but the files under {} hold only {own} declaration(s), and at least {fewest_of_its_own} are expected. \
            "antt does not admit all of {what}: it ended with {} and {counted}. What it said, 60 lines at most:\n{}\n\
            "Set {variable} to the whole path of the folder that holds the antt-project.json of {what}, usually {usually}."
            "There is no antt-project.json in {}. {what_to_set}",
            && (name == "antt-project.json" || path.extension().is_some_and(|e| e == "antt"))
            )
            .and_then(|l| num_before(l, " not,"));
            .args(["check", "."])
            .chain(
            .collect();
            .current_dir(&texts)
            .env("ANTT_CACHE_DIR", scratch.join("cache"))
            .env_remove("ANTT_CACHE_DEBUG")
            .expect("antt runs");
            .file_type()
            .filter(|l| l.starts_with("./") && !l.starts_with("./../") && l.contains(".antt: "))
            .filter(|l| {
            .filter_map(|l| num_before(l, " declaration(s) admitted"))
            .find(|l| l.contains(" checked together: "))
            .join(format!("antt-test-consumer-{}", unique()));
            .lines()
            .lines()
            .lines()
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .output()
            .rev()
            .sum();
            .take(60)
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            advice,
            antt.display(),
            copy_texts(&path, &to.join(&name));
            fewest_of_its_own,
            folder.display()
            folder.display()
            folder.display(),
            folder.join("antt-project.json").is_file(),
            named_by(variable).unwrap_or_else(|| panic!("{variable} is not set. {what_to_set}"));
            out.status,
            out.status.code() == Some(0) && not_admitted == Some(0),
            own >= *fewest_of_its_own,
            said.join("\n"),
            std::fs::copy(&path, to.join(&name))
            std::os::unix::fs::symlink(&antt, scratch.join(link)).expect("a link to this tree");
            String::from_utf8_lossy(&out.stderr),
            String::from_utf8_lossy(&out.stdout),
            super::antt_program()
            usually,
            variable,
            what,
            |n| format!("counts {n} declaration(s) as not admitted"),
            || "printed no line that sums up the project".to_string(),
            })
        );
        );
        );
        );
        );
        );
        .expect("antt's own folder")
        // antt prints a line for each file. One of the project's own is named from the folder that antt ran in (`./Lib/…antt: `), one
        // line for each file that is admitted whole; the first 60 lines of that.
        // of antt's libraries through the link (`./../antt/…`). The lines that sum up a library begin `./antt-project.json: `.
        // What a failure shows: antt's refusals (stdout, without its notes and warnings) and whatever it says on stderr besides its
        assert!(
        assert!(
        assert!(
        copy_texts(&folder, &texts);
        for link in ["antt", "a/b/c/antt"] {
        if kind.is_dir() {
        let (path, name) = (entry.path(), entry.file_name());
        let (stdout, stderr) = (
        let _ = std::fs::remove_dir_all(&scratch);
        let antt = antt_folder();
        let Consumer {
        let counted = not_admitted.map_or_else(
        let entry = entry.unwrap_or_else(|e| panic!("{}: {e}", from.display()));
        let folder =
        let kind = entry
        let mut aside = false;
        let not_admitted = stderr
        let out = Command::new(super::antt_program())
        let own: usize = stderr
        let said: Vec<&str> = stdout
        let scratch = option_env!("CARGO_TARGET_TMPDIR")
        let texts = scratch.join("a/b/c/texts");
        let what_to_set = format!(
        {
        }
        }
        } = self;
        } else if kind.is_file()
    /// antt admits every declaration, and the project's own files hold as many as are expected.
    /// Checks the texts as one project, from an empty cache, over this tree's libraries. Panics unless the variable leads to a project,
    /// gate would pass where the variable names some other, smaller project.
    /// The project's own files must hold at least this many admitted declarations; antt's libraries do not count. Without it the
    /// The variable that names the folder of the project's `antt-project.json`.
    /// What the message ends with where antt refuses something: what its reader is to do.
    /// What the messages call the texts, as in "antt does not admit all of …".
    /// Where that folder usually is, for the message that asks for the variable.
    for entry in std::fs::read_dir(from).unwrap_or_else(|e| panic!("{}: {e}", from.display())) {
    let named = std::env::var_os(variable).filter(|v| !v.is_empty())?;
    pub advice: &'a str,
    pub fewest_of_its_own: usize,
    pub fn every_declaration_is_admitted(&self) {
    pub usually: &'a str,
    pub variable: &'a str,
    pub what: &'a str,
    Some(std::path::absolute(&named).unwrap_or_else(|e| panic!("{variable}: {e}")))
    std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
    std::fs::create_dir_all(to).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
    }
    }
#![allow(dead_code)] // (each test crate uses some of these)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! antt's folder, and its project file names antt's libraries as `../antt/…` or `../../../../antt/…`. So its texts are copied into a scratch
//! folder with a link `antt` to this tree at both places, and this build's `antt check` runs there. Nothing outside that folder is written.
//! For a test over a consumer's project. A consumer's project lives outside
/// A consumer's project, and what its gate asks of it.
/// antt's own folder: the tree that this build was made from.
/// Copies the project file and every `.antt` file under `from` to the same place under `to`. Links are not followed.
/// The folder that `variable` names. A variable that is set to nothing counts as unset. A relative path is read from the folder in
/// which the test runs, `crates/antt`, and is returned whole, so that a message shows where it led.
fn antt_folder() -> PathBuf {
fn copy_texts(from: &Path, to: &Path) {
fn named_by(variable: &str) -> Option<PathBuf> {
impl Consumer<'_> {
pub struct Consumer<'a> {
use std::path::{Path, PathBuf};
use std::process::Command;
use super::{num_before, unique};
}
}
}
}
}
