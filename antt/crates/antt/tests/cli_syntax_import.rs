










            "{args:?}: {err}"
            .args(args)
            .current_dir(&self.0)
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .expect("antt runs");
            .join(format!("antt-syntax-import-{tag}-{}", std::process::id()));
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .output()
            err.starts_with(&format!("Proof.antt:{WORDS}")),
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
        &["fmt", "--check", "Proof.antt"],
        &["fmt", "--stdout", "Proof.antt"],
        &["fmt", "Proof.antt"][..],
        (
        )
        );
        assert!(
        assert_eq!(code, Some(1), "{args:?}: {out}\n{err}");
        assert_eq!(now, SRC, "{args:?}");
        assert_eq!(out, "", "{args:?}");
        common::scratch_project(&dir);
        common::write(dir.join("Proof.antt"), SRC).expect("a file");
        Dir(dir)
        let (code, out, err) = dir.antt(args);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let now = std::fs::read_to_string(dir.0.join("Proof.antt")).expect("still there");
        let out = Command::new(common::antt_program())
        std::fs::create_dir_all(&dir).expect("a directory");
    // (the lexer says it, at the first use: nobody here knows where that ends)
    ] {
    assert!(out.contains(&format!("Proof.antt:{WORDS}")), "{out}\n{err}");
    assert_eq!(code, Some(1), "{out}\n{err}");
    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
    fn drop(&mut self) {
    fn new(tag: &str) -> Dir {
    for args in [
    let (code, out, err) = dir.antt(&["check", "Proof.antt"]);
    let dir = Dir::new("check");
    let dir = Dir::new("fmt");
    }
    }
    }
    }
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! a toy: `antt-elab`'s `tests/plugin.rs`.)
//! no plug-in, so it can neither check nor format such a file: both say so at the import, in the same
//! The command line on a file that imports syntax. The `antt` binary registers
//! words, and `fmt` leaves the file as it is. (What happens WITH a plug-in is tested in process, with
/// A fresh directory with `SRC` in it as `Proof.antt`, removed on drop.
const SRC: &str = "from   Rattle.hello.copy_in use syntax ⟦◌⟧, function\n\nabbrev pub lemma :   P ⟦len⟧ ⟦*src (⟧\nlemma = function\n";
const WORDS: &str = "1:8: Parse: module `Rattle.hello.copy_in`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `Rattle` here";
fn check_says_that_no_plugin_is_registered() {
fn fmt_refuses_in_the_same_words_and_leaves_the_file() {
impl Dir {
impl Drop for Dir {
mod common;
struct Dir(std::path::PathBuf);
use std::process::Command;
}
}
}
}
