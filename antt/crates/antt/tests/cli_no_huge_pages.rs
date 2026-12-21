



        .arg("lsp")
        .expect("antt starts");
        .spawn()
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
    // (once it answers, `main` has begun)
    antt.wait().expect("antt ends");
    assert!(status.contains("THP_enabled:\t0"), "{status}");
    drop(to);
    from.read_exact(&mut [0]).expect("antt answers");
    let ask = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#;
    let mut antt = Command::new(common::antt_program())
    let mut from = antt.stdout.take().expect("a pipe");
    let mut to = antt.stdin.take().expect("a pipe");
    let status = status.expect("the process's status");
    let status = std::fs::read_to_string(format!("/proc/{}/status", antt.id()));
    write!(to, "Content-Length: {}\r\n\r\n{ask}", ask.len()).expect("antt reads");
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A running `antt` has transparent huge pages turned off, however its allocator was built.
fn a_running_antt_gets_no_huge_pages() {
mod common;
use std::io::{Read, Write};
use std::process::{Command, Stdio};
}
