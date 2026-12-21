// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module's file may lie in the folder of its children.

mod common;

use std::process::Command;

#[test]
fn a_module_has_its_file_beside_its_folder_or_in_it() {
    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("antt-lib-files-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    let check = |what: &str| {
        let out = Command::new(common::antt_program())
            .current_dir(&dir)
