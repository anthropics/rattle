



            "Wheres.antt",
            "x = ".to_string() + &"y where y = ".repeat(DEEP) + "z",
            "{name}: {err}"
            .args(["fmt", name])
            .current_dir(&dir)
            .expect("antt runs");
            .output()
            err.contains("ResourceLimit: deep nesting: formatting would indent"),
        (
        ("Modules.antt", "mod _ where ".repeat(DEEP)),
        ("Mutuals.antt", "mutual ".repeat(DEEP) + "x = y"),
        ),
        );
        .join(format!("antt-fmt-deep-nest-{}", std::process::id()));
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        assert!(
        assert!(now == src, "{name}: the file was rewritten");
        assert_eq!(out.status.code(), Some(3), "{name}: {err}");
        common::write(dir.join(name), &src).expect("a file");
        let err = String::from_utf8_lossy(&out.stderr);
        let now = std::fs::read_to_string(dir.join(name)).expect("still there");
        let out = Command::new(common::antt_program())
    ] {
    const DEEP: usize = 100_000;
    for (name, src) in [
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    std::fs::create_dir_all(&dir).expect("a directory");
    }
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`antt_elab::fmt::MAX_INDENT`) and left as it is. Without the bound a deeper nest ends the process,
//! `antt fmt` on blocks nested so deep that their canonical layout, which grows with the square of
//! the depth, would take 10 GB: the file is refused in the formatter's words
//! when an allocation fails.
fn a_nest_whose_layout_would_be_huge_is_refused_and_the_file_left() {
mod common;
use std::process::Command;
}
