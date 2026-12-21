// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `tools/nesting-floor/floor.py` on the build under test: the floor under how deep a text may nest, asked before a
//! landing. The comment at the top of the tool says what the number is, and that each profile tells of itself.
//!
//! The tool writes antt text of its own, and reads antt's exit statuses and one line of its output. So a change to antt's
//! syntax or messages that breaks those is seen here too.
#![cfg(target_os = "linux")] // the depths were measured on x86-64 Linux

mod common;

use std::path::Path;
use std::process::Command;

/// The tool's exit status and what it printed, called with the build under test and `more`.
fn tool(more: &[&str]) -> (Option<i32>, String) {
    let ran = Command::new(common::python3())
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/nesting-floor/floor.py"))
        .arg(common::antt_program())
        .args(more)
        .output()
        .expect("python3 runs");
    let said = [ran.stdout, ran.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
    (ran.status.code(), said.concat())
