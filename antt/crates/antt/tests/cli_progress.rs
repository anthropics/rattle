// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The line that a terminal shows while antt checks.

mod common;

use std::process::Command;

/// Runs its arguments with a terminal for standard error, and passes on what the terminal got.
const ON_A_TERMINAL: &str = r"
import os, pty, subprocess, sys
ours, its = pty.openpty()
run = subprocess.Popen(sys.argv[1:], stderr=its)
os.close(its)
try:
    while got := os.read(ours, 4096):
        sys.stderr.buffer.write(got)
except OSError:
    pass
sys.exit(run.wait())
";
/// The end of the last drawing, and the erasing.
const ERASED: &str = "\x1b8\x1b[K";
const BASE: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
/// Four million calls, to outlast the wait before the first drawing. Then a refusal.
const SLOW: &str = "from l.Base use ℕ, zero, suc

data Way : Type 0 where
  here : Way
  left : Way → Way
  right : Way → Way

abbrev both : ℕ → ℕ → ℕ
both zero b = b
both (suc a) b = b

abbrev calls : ℕ → Way → ℕ
calls zero w = zero
calls (suc n) w = both (calls n (left w)) (calls n (right w))

abbrev At : ℕ → Type 0
At zero = ℕ
At (suc n) = ℕ

slow : At (calls 22 here)
slow = zero

wrong : ℕ
wrong = ℕ
";

struct Project(std::path::PathBuf);

impl Project {
    fn new() -> Project {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-progress-{}", common::unique()));
        std::fs::create_dir_all(dir.join("src")).expect("a folder");
