// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The command line on a file that imports syntax. The `antt` binary registers
//! no plug-in, so it can neither check nor format such a file: both say so at the import, in the same
//! words, and `fmt` leaves the file as it is. (What happens WITH a plug-in is tested in process, with
//! a toy: `antt-elab`'s `tests/plugin.rs`.)

mod common;

use std::process::Command;

const SRC: &str = "from   Rattle.hello.copy_in use syntax ⟦◌⟧, function\n\nabbrev pub lemma :   P ⟦len⟧ ⟦*src (⟧\nlemma = function\n";

const WORDS: &str = "1:8: Parse: module `Rattle.hello.copy_in`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `Rattle` here";

/// A fresh directory with `SRC` in it as `Proof.antt`, removed on drop.
struct Dir(std::path::PathBuf);

impl Dir {
    fn new(tag: &str) -> Dir {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-syntax-import-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a directory");
        common::scratch_project(&dir);
        common::write(dir.join("Proof.antt"), SRC).expect("a file");
        Dir(dir)
    }

    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .expect("antt runs");
        (
            out.status.code(),
