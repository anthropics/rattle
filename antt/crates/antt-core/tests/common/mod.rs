// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What both test programs use.

use std::path::PathBuf;

/// An empty folder that goes when this is dropped.
pub struct Scratch(pub PathBuf);

impl Scratch {
    pub fn new(tag: &str) -> Scratch {
        let at = std::env::temp_dir().join(format!("antt-core-{tag}-{}", std::process::id()));
        _ = std::fs::remove_dir_all(&at);
        std::fs::create_dir_all(&at).expect("a folder");
        Scratch(at)
    }

    /// Writes `bytes` at `path` in the folder. The result is the whole path.
    pub fn put(&self, path: &str, bytes: impl AsRef<[u8]>) -> String {
        let at = self.0.join(path);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("a folder");
        std::fs::write(&at, bytes).expect("a file");
        self.at(path)
    }

    pub fn at(&self, path: &str) -> String {
        self.0.join(path).to_str().expect("text").into()
    }
}

impl Drop for Scratch {
