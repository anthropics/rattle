// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reader that links `antt-formats` and no elaborator takes a checked file apart, and writes the same bytes again.

mod common;

use antt_formats::envelope::sealed;
use antt_formats::head::{OwnLines, Stated};
use antt_formats::rows::Interface;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Default)]
struct Unread(BTreeMap<String, String>);

impl OwnLines for Unread {
    fn take(&mut self, key: &str, _: &str, line: &str) -> Result<(), String> {
        *self.0.entry(key.into()).or_default() += &format!("{line}\n");
        Ok(())
    }

    fn lacks(&self) -> Option<&'static str> {
        None
    }
}

#[test]
fn each_file_of_the_libraries_and_of_the_fixtures_comes_back() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let cache = std::env::temp_dir().join(format!("antt-formats-{}", common::unique()));
    for folder in ["lib", "fixtures/surface/accept", "fixtures/surface/report"] {
        let mut antt = std::process::Command::new(common::antt_program());
        antt.env("ANTT_CACHE_DIR", &cache);
        (antt.args(["check", "--allow-holes"]).arg(root.join(folder)))
