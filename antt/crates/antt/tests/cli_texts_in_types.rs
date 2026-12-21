// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a refusal shows of a type that computes to a quoted text (spec §7.2), through the built binary.

mod common;

use std::path::PathBuf;
use std::process::Command;

/// What `antt check` prints of `text`, below a type `Why` that holds a text, on one line.
fn check(tag: &str, text: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("texts-in-types-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("made");
    let project = r#"{ "name": "t", "src": ".", "native-extensions": ["nat", "char", "string"] }"#;
    std::fs::write(dir.join("antt-project.json"), project).expect("written");
    let head = "from Prim.Native.Nat use ℕ, zero, suc\nfrom Prim.Native.String use String\n\ndata Why (s : String) (A : Type 0) : Type 0 where\n\n";
    std::fs::write(dir.join("Lib.antt"), format!("{head}{text}")).expect("written");
    let out = Command::new(common::antt_program())
        .args(["check", "--no-cache"])
        .arg(dir.join("Lib.antt"))
        .output()
        .expect("antt runs");
    let _ = std::fs::remove_dir_all(&dir);
    let printed = String::from_utf8_lossy(&out.stdout);
    printed.split_whitespace().collect::<Vec<_>>().join(" ")
}

