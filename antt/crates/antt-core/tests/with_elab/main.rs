// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt-core held to the elaborator: what it has built in, and files that the elaborator wrote. The tests that need no elaborator are in tests/core.

#[path = "../../src/built_in.rs"]
#[expect(dead_code)]
mod built_in;
#[path = "../common/mod.rs"]
mod common;
mod made;
mod written;

use antt_elab::session::{Cache, CheckOptions, LibraryChecked, check_project};
use antt_terms::globals::ItemRef;
use antt_terms::native::NativeRegistry;
use antt_terms::{Globals, StackBudget};
use antt_text::digest::Hashed;
use antt_text::session::item_name;
use common::*;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The elaborator's check of the project at `dir`, with holes allowed and the extensions enabled.
fn check(dir: &Path, cache: Option<&str>, stack: StackBudget) -> LibraryChecked {
    let project = antt_elab::project::Project::read(&dir.join("antt-project.json"));
    let project = project.expect("a project");
    let mut opts = CheckOptions::on(stack);
    let natives = NativeRegistry::new(antt_native::ALL).select("nat,char,string");
    opts.natives = natives.expect("they are there");
