





             open_level : Passes 1\nopen_level = tt\n\nclosed : Unit {{0}} → Passes 1\nclosed u = u\n\nlooked_up : ℕ\nlooked_up = by 1\n"
            "abbrev At : ℕ → Type 0\nAt zero = Why \"tag\" ℕ\nAt (suc n) = Why \"tag\" ({long})\n\nt : At 0 → At 1\nt x = x\n"
            "abbrev Passes : ℕ → Type 0\nPasses zero = Unit {{0}}\nPasses (suc n) = {why}\n\nby : (n : ℕ) → ⦃t : Passes n⦄ → ℕ\nby n = 0\n\n\
        "no sum of the hypotheses gives it ".repeat(8)
        "shared",
        "whole",
        "Why \"{}.\" ℕ",
        &format!(
        &format!(
        ),
        ),
        .arg(dir.join("Lib.antt"))
        .args(["check", "--no-cache"])
        .expect("antt runs");
        .join(format!("texts-in-types-{tag}-{}", std::process::id()));
        .output()
    );
    );
    );
    assert!(out.contains("differ only where one has"), "{out}");
    assert_eq!(out.matches(&format!("`{why}`")).count(), 3, "{out}");
    let _ = std::fs::remove_dir_all(&dir);
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
    let head = "from Prim.Native.Nat use ℕ, zero, suc\nfrom Prim.Native.String use String\n\ndata Why (s : String) (A : Type 0) : Type 0 where\n\n";
    let long = ["ℕ"; 30].join(" × ");
    let out = check(
    let out = check(
    let out = Command::new(common::antt_program())
    let printed = String::from_utf8_lossy(&out.stdout);
    let project = r#"{ "name": "t", "src": ".", "native-extensions": ["nat", "char", "string"] }"#;
    let why = format!(
    printed.split_whitespace().collect::<Vec<_>>().join(" ")
    std::fs::create_dir_all(&dir).expect("made");
    std::fs::write(dir.join("antt-project.json"), project).expect("written");
    std::fs::write(dir.join("Lib.antt"), format!("{head}{text}")).expect("written");
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a refusal shows of a type that computes to a quoted text (spec §7.2), through the built binary.
/// In a mismatch, beside a type that is open or not, and where an instance argument is not filled.
/// Two sides that share a text are still told by the place where they differ.
/// What `antt check` prints of `text`, below a type `Why` that holds a text, on one line.
fn a_shared_text_does_not_hide_the_place() {
fn check(tag: &str, text: &str) -> String {
fn the_text_is_quoted_whole() {
mod common;
use std::path::PathBuf;
use std::process::Command;
}
}
}
