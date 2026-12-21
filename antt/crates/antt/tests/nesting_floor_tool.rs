





            && said.contains("It ran out of stack."),
            && said.contains("with the verdict out-of-stack")
        "{status:?}: {said}"
        "{status:?}: {said}"
        .arg(common::antt_program())
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/nesting-floor/floor.py"))
        .args(more)
        .expect("python3 runs");
        .output()
        status == Some(0) && said.contains("admits a nest of 56,000 recursive calls"),
        status == Some(1)
    (ran.status.code(), said.concat())
    );
    );
    assert!(
    assert!(
    let (status, said) = tool(&["600000"]);
    let (status, said) = tool(&[]);
    let ran = Command::new(common::python3())
    let said = [ran.stdout, ran.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
#![cfg(target_os = "linux")] // the depths were measured on x86-64 Linux
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `tools/nesting-floor/floor.py` on the build under test: the floor under how deep a text may nest, asked before a
//! landing. The comment at the top of the tool says what the number is, and that each profile tells of itself.
//! syntax or messages that breaks those is seen here too.
//! The tool writes antt text of its own, and reads antt's exit statuses and one line of its output. So a change to antt's
/// The floor. If it gives way, a level of the nest has grown by a quarter or so: the tool says where to look. (It passes
/// The tool's exit status and what it printed, called with the build under test and `more`.
/// the tool's two controls on the way: antt admits the tool's text, and refuses it with a clause of the wrong type.)
/// what a stack of 1,024 MiB holds: this profile admits 240,000 calls and not 400,000. If antt admits it one day, raise it.
/// Where antt does run out of stack, the tool finds that in what antt prints, and blames the stack. The depth is far beyond
fn the_build_under_test_admits_the_floor() {
fn the_tool_finds_antts_verdict_where_the_stack_runs_out() {
fn tool(more: &[&str]) -> (Option<i32>, String) {
mod common;
use std::path::Path;
use std::process::Command;
}
}
}
