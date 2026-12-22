



            .args(["check", what])
            .current_dir(&dir)
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .expect("antt runs");
            .output()
        (out.status.success(), said.contains("it has two files"))
        .join(format!("antt-lib-files-{}", std::process::id()));
        assert_eq!(check(what), (false, true), "{what}");
        assert_eq!(check(what), (true, false), "{what}");
        let at = dir.join(file);
        let out = Command::new(common::antt_program())
        let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    assert_eq!(check("."), (true, false));
    for what in [".", ".", "src/A/Lib.antt", "src/A/B.antt"] {
    for what in [".", "src/A/Lib.antt", "src/A.antt", "src/Lib.antt"] {
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let check = |what: &str| {
    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
    let write = |file: &str, text: &str| {
    std::fs::remove_file(dir.join("src/A/Lib.antt")).expect("removed");
    write("antt-project.json", r#"{"name": "l"}"#);
    write("src/A.antt", "pub mod B\n");
    write("src/A/B.antt", "abbrev pub t : Type 1\nt = Type 0\n");
    write("src/A/Lib.antt", "pub mod B\n");
    write("src/Lib.antt", "pub mod A\n");
    }
    }
    };
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A module's file may lie in the folder of its children.
fn a_module_has_its_file_beside_its_folder_or_in_it() {
mod common;
use std::process::Command;
}
