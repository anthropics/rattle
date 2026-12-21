








            "{args:?}:\n{again}"
            got == status && (got == 3 || again == said),
        );
        .args(["300", env!("CARGO_BIN_EXE_antt-core")])
        .args(args)
        .expect("it runs");
        .output()
        _ = std::fs::remove_dir_all(&at);
        _ = std::fs::remove_dir_all(&self.0);
        assert!(
        assert!(said.contains(it), "{args:?}: no `{it}` in\n{said}");
        let (got, again) = core(&[&["-j", "4"], args].concat());
        let at = self.0.join(path);
        let at = std::env::temp_dir().join(format!("antt-core-{tag}-{}", std::process::id()));
        Scratch(at)
        self.0.join(path).to_str().expect("text").into()
        self.at(path)
        std::fs::create_dir_all(&at).expect("a folder");
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("a folder");
        std::fs::write(&at, bytes).expect("a file");
    (run.status.code().expect("an exit status"), said)
    /// Writes `bytes` at `path` in the folder. The result is the whole path.
    assert_eq!(got, status, "{args:?}:\n{said}");
    fn drop(&mut self) {
    for it in words {
    if !args.contains(&"-j") {
    let (got, said) = core(args);
    let run = std::process::Command::new("timeout")
    let said = String::from_utf8([run.stdout, run.stderr].concat()).expect("text");
    pub fn at(&self, path: &str) -> String {
    pub fn new(tag: &str) -> Scratch {
    pub fn put(&self, path: &str, bytes: impl AsRef<[u8]>) -> String {
    }
    }
    }
    }
    }
    }
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What both test programs use.
/// An empty folder that goes when this is dropped.
/// On one thread, and in the same words on several.
/// The exit status, and what was printed: standard output, then standard error.
impl Drop for Scratch {
impl Scratch {
pub fn core(args: &[&str]) -> (i32, String) {
pub fn ends(args: &[&str], status: i32, words: &[&str]) {
pub struct Scratch(pub PathBuf);
use std::path::PathBuf;
}
}
}
}
