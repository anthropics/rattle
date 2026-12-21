// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For a test over a consumer's project. A consumer's project lives outside
//! antt's folder, and its project file names antt's libraries as `../antt/…` or `../../../../antt/…`. So its texts are copied into a scratch
//! folder with a link `antt` to this tree at both places, and this build's `antt check` runs there. Nothing outside that folder is written.
#![allow(dead_code)] // (each test crate uses some of these)

use super::{num_before, unique};
use std::path::{Path, PathBuf};
use std::process::Command;

/// antt's own folder: the tree that this build was made from.
fn antt_folder() -> PathBuf {
    std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .expect("antt's own folder")
}

/// The folder that `variable` names. A variable that is set to nothing counts as unset. A relative path is read from the folder in
/// which the test runs, `crates/antt`, and is returned whole, so that a message shows where it led.
fn named_by(variable: &str) -> Option<PathBuf> {
    let named = std::env::var_os(variable).filter(|v| !v.is_empty())?;
    Some(std::path::absolute(&named).unwrap_or_else(|e| panic!("{variable}: {e}")))
}

/// A consumer's project, and what its gate asks of it.
pub struct Consumer<'a> {
    /// What the messages call the texts, as in "antt does not admit all of …".
    pub what: &'a str,
    /// The variable that names the folder of the project's `antt-project.json`.
    pub variable: &'a str,
    /// Where that folder usually is, for the message that asks for the variable.
    pub usually: &'a str,
    /// The project's own files must hold at least this many admitted declarations; antt's libraries do not count. Without it the
    /// gate would pass where the variable names some other, smaller project.
    pub fewest_of_its_own: usize,
    /// What the message ends with where antt refuses something: what its reader is to do.
    pub advice: &'a str,
}

/// Copies the project file and every `.antt` file under `from` to the same place under `to`. Links are not followed.
fn copy_texts(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
    for entry in std::fs::read_dir(from).unwrap_or_else(|e| panic!("{}: {e}", from.display())) {
        let entry = entry.unwrap_or_else(|e| panic!("{}: {e}", from.display()));
        let (path, name) = (entry.path(), entry.file_name());
        let kind = entry
            .file_type()
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        if kind.is_dir() {
            copy_texts(&path, &to.join(&name));
        } else if kind.is_file()
            && (name == "antt-project.json" || path.extension().is_some_and(|e| e == "antt"))
        {
            std::fs::copy(&path, to.join(&name))
                .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        }
    }
}

impl Consumer<'_> {
    /// Checks the texts as one project, from an empty cache, over this tree's libraries. Panics unless the variable leads to a project,
    /// antt admits every declaration, and the project's own files hold as many as are expected.
    pub fn every_declaration_is_admitted(&self) {
        let Consumer {
            what,
            variable,
            usually,
            fewest_of_its_own,
            advice,
        } = self;
        let what_to_set = format!(
            "Set {variable} to the whole path of the folder that holds the antt-project.json of {what}, usually {usually}."
        );
        let folder =
            named_by(variable).unwrap_or_else(|| panic!("{variable} is not set. {what_to_set}"));
        assert!(
            folder.join("antt-project.json").is_file(),
            "There is no antt-project.json in {}. {what_to_set}",
            folder.display()
