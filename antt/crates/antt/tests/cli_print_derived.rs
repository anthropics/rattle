




        "{}",
        .args(["print", "--no-cache", "Lib.antt"])
        .current_dir(&dir)
        .expect("antt runs");
        .output()
        dir.join("antt-project.json"),
        include_str!("data/derived_blocks.printed.txt"),
        include_str!("data/derived_blocks.txt"),
        include_str!("data/derived_plain.printed.txt"),
        include_str!("data/derived_plain.txt"),
        printed.len(),
        r#"{"name": "s", "src": "."}"#,
        said.len(),
        String::from_utf8_lossy(&out.stderr)
    )
    );
    );
    );
    .expect("written");
    assert_eq!(
    assert_eq!(differs, None, "printed, and wanted");
    let differs = said.lines().zip(printed.lines()).find(|(a, b)| a != b);
    let dir = std::env::temp_dir().join(format!("antt-print-derived-{}", common::unique()));
    let out = std::process::Command::new(common::antt_program())
    let said = String::from_utf8_lossy(&out.stdout);
    prints(
    prints(
    std::fs::create_dir_all(&dir).expect("a folder");
    std::fs::remove_dir_all(&dir).expect("removed");
    std::fs::write(
    std::fs::write(dir.join("Lib.antt"), text).expect("written");
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What antt derives from a `data` or `record` declaration (s6 §6.7) has the names, types and terms on which other texts rest: `antt print` gives what the file beside the text holds.
fn of_blocks_and_dependent_fields() {
fn of_plain_types_families_and_records() {
fn prints(text: &str, printed: &str) {
mod common;
}
}
}
