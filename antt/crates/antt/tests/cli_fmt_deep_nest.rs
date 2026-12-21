// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt fmt` on blocks nested so deep that their canonical layout, which grows with the square of
//! the depth, would take 10 GB: the file is refused in the formatter's words
//! (`antt_elab::fmt::MAX_INDENT`) and left as it is. Without the bound a deeper nest ends the process,
//! when an allocation fails.

mod common;

use std::process::Command;

#[test]
fn a_nest_whose_layout_would_be_huge_is_refused_and_the_file_left() {
    const DEEP: usize = 100_000;
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .join(format!("antt-fmt-deep-nest-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a directory");
    for (name, src) in [
        ("Modules.antt", "mod _ where ".repeat(DEEP)),
        ("Mutuals.antt", "mutual ".repeat(DEEP) + "x = y"),
