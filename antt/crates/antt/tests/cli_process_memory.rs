// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `--process-memory SIZE` through the command line (crates/antt-meter): a text that makes the process
//! hold far more than SIZE, for far longer than the 10 ms between two looks, ends it with one line and
//! exit status 3, whichever part of antt holds the memory. No time is asserted, and nothing turns on
//! how soon the watching thread runs: each text needs several times SIZE, and would hold it for
//! seconds or minutes.
#![cfg(target_os = "linux")]

mod common;

use std::process::Command;

/// A fresh directory, removed on drop.
struct Dir(std::path::PathBuf);

impl Dir {
    fn new(tag: &str) -> Dir {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-process-memory-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a directory");
        common::scratch_project(&dir);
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
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// One `mod _` block with `params` parameters round `groups` definitions:
/// the scope checker alone holds some 27 bytes for each parameter of each group.
fn block(params: usize, groups: usize) -> String {
    let names: Vec<String> = (0..params).map(|k| format!("a{k}")).collect();
    let mut text = format!("mod _ ({} : Type 0) where\n", names.join(" "));
    for g in 0..groups {
        text += &format!("  g{g} : Type 1\n  g{g} = Type 0\n");
    }
    text
}

/// `deep` extension types, each in the face of the one before, well typed. No level keeps a copy of what the faces around it assume.
fn faces(deep: usize) -> String {
    let mut text = "data S : Type 0 where\n  a : S\n\nf : Type 0\nf =\n".to_string();
    text += "  (i0 : 𝕀) → S [ i0 = 0 ↦\n";
    for k in 1..deep {
        text += &format!("  let p{k} : (i{k} : 𝕀) → S [ i{k} = 0 ↦\n");
    }
    text + "  a\n" + &"  ] = λ _. a in a\n".repeat(deep - 1) + "  ]\n"
}

#[test]
fn a_process_that_holds_more_than_its_limit_ends_with_one_line_and_status_3() {
    let dir = Dir::new("over");
    common::write(dir.0.join("Faces.antt"), faces(7_000)).expect("a file");
    // (scoping: about 1.3 GB; the whole check several times that, over minutes)
    common::write(dir.0.join("Block.antt"), block(100_000, 500)).expect("a file");
    // (the formatter: 499 blocks round 300,000 statements on lines of their own give 300 MB of output)
    let head = "mod _ where ".repeat(499) + "x = do ";
    let layout = format!(
        "{head}a\n{}{}a",
        " ".repeat(head.len()),
        "a;".repeat(300_000)
    );
    common::write(dir.0.join("Layout.antt"), &layout).expect("a file");
    for args in [
        &[
            "check",
            "--no-cache",
            "-j",
            "1",
            "--process-memory",
            "256MiB",
            "Block.antt",
        ][..],
        &[
            "--process-memory",
            "256MiB",
            "report",
            "--no-cache",
            "Block.antt",
        ],
        &[
            "check",
            "--no-cache",
            "-j",
            "4",
            "--process-memory",
            "256MiB",
            "Block.antt",
        ],
        &["fmt", "--process-memory", "128MiB", "Layout.antt"],
    ] {
        let (code, out, err) = dir.antt(args);
        assert_eq!(code, Some(3), "{args:?}: {out}\n{err}");
        assert!(
            err.contains("antt: out of room: this process holds "),
            "{args:?}: {err}"
        );
        assert_eq!(out, "", "{args:?}: nothing is reported");
    }
    let (code, out, err) = dir.antt(&[
        "check",
        "--no-cache",
        "--process-memory",
        "256MiB",
        "Faces.antt",
    ]);
    assert_eq!(code, Some(0), "{out}\n{err}");
    let kept = std::fs::read_to_string(dir.0.join("Layout.antt")).expect("the file");
    assert!(kept == layout, "the file is left as it was");
}

/// The limit is on the run, with however many threads.
#[test]
fn threads_are_held_to_the_limit_together() {
    let dir = Dir::new("together");
    for k in 0..4 {
        common::write(dir.0.join(format!("Block{k}.antt")), block(100_000, 300)).expect("a file");
    }
    let args = [
        "check",
        "--no-cache",
        "-j",
        "4",
        "--process-memory",
        "768MiB",
        ".",
    ];
