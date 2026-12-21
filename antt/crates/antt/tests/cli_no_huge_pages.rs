// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A running `antt` has transparent huge pages turned off, however its allocator was built.

mod common;

use std::io::{Read, Write};
use std::process::{Command, Stdio};

#[test]
fn a_running_antt_gets_no_huge_pages() {
    let mut antt = Command::new(common::antt_program())
        .arg("lsp")
        .stdin(Stdio::piped())
