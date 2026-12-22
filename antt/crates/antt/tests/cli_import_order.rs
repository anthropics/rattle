









                "0 declaration(s) admitted".to_string(),
                assert!(said.contains(&s), "{s}: {said}");
                format!("{is} cannot be brought in as `t` too"),
                format!("{was} is already brought in as `t`"),
            "0 declaration(s) admitted, 0 rejected, 0 with holes; stopped before the end of the file",
            "a `from` line stands at the top of its file, above every declaration",
            // (the reader of the text refuses it, so nothing of the file is checked)
            ] {
            assert!(said.contains(s), "{s}: {said}");
            assert_eq!(code, Some(1), "{said}");
            for s in [
            let (code, said) = check(&project, &cache, text, flags);
            }
         abbrev pub g : Two → Two\ng t = Kit.a\ng u = Kit.b\n"
         abbrev pub pick : Two\npick = t\n\n\
        "abbrev one : Type 1\none = Type 0\n",
        "abbrev pick : Two\npick = a\n",
        "from probe.Kit use Two, a\n",
        "use probe.Kit\nfrom probe.Kit use Two, {items}\n\n\
        (module("a as t, b as t, b as u"), "`Kit.a`", "`Kit.b`"),
        (module("b as t, a as t, b as u"), "`Kit.b`", "`Kit.a`"),
        .arg("check")
        .arg(project.join("src/M.antt"))
        .args(flags)
        .env("ANTT_CACHE_DIR", cache)
        .env_remove("ANTT_CACHE_DEBUG")
        .expect("antt runs");
        .expect("the project file");
        .join(format!("antt-test-import-order-{}", common::unique()))
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .output()
        ] {
        assert_eq!(code, Some(0), "{said}");
        assert_eq!(code, Some(0), "{said}");
        assert_eq!(code, Some(1), "{said}");
        for (text, was, is) in &clashing {
        for s in [
        let (code, said) = check(&project, &cache, &apart, flags);
        let (code, said) = check(&project, &cache, &format!("{first}{import}{second}"), flags);
        let (code, said) = check(&project, &cache, &format!("{import}{first}{second}"), flags);
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
        }
        }
    (out.status.code(), said)
    (project, cache)
    )
    );
    // without a cache; then over one cache that holds the records of the text that names them apart
    // without a cache; then over one cache that holds the records of the text with its `from` line on top
    ];
    common::write(project.join("antt-project.json"), r#"{ "name": "probe" }"#)
    common::write(project.join("src/Kit.antt"), KIT).expect("the library");
    common::write(project.join("src/M.antt"), text).expect("the module is written");
    for flags in [&["--no-cache"][..], &[]] {
    for flags in [&["--no-cache"][..], &[]] {
    format!(
    let (import, first, second) = (
    let (project, cache) = (dir.join("project"), dir.join("cache"));
    let (project, cache) = project_and_cache(&dir);
    let (project, cache) = project_and_cache(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let apart = module("a as t, b as u");
    let clashing = [
    let dir = scratch();
    let dir = scratch();
    let out = Command::new(common::antt_program())
    let said =
    option_env!("CARGO_TARGET_TMPDIR")
    std::fs::create_dir_all(project.join("src")).expect("the project's folder");
    }
    }
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`a as t, b as t`), whichever comes first, and a `use` line below a declaration.
//! `antt check` refuses a `use` line that puts two constructors of one data type under one spelling
//! like text that is accepted.
//! the binary does with each refusal: exit code 1, also over a cache that holds the records of a
//! The rules' cases are unit tests of `antt_elab` (`tests/modules.rs`). This holds what
/// A module that brings in `Two` and `items`, with `t` in a term and in a pattern.
/// A project with the module `Kit`, and a folder for a cache, both under `dir`.
/// The exit code, and all that was printed.
const KIT: &str = "pub data Two : Type 0 where\n  a : Two\n  b : Two\n";
fn a_use_line_below_a_declaration_is_refused() {
fn check(project: &Path, cache: &Path, text: &str, flags: &[&str]) -> (Option<i32>, String) {
fn module(items: &str) -> String {
fn project_and_cache(dir: &Path) -> (PathBuf, PathBuf) {
fn scratch() -> PathBuf {
fn two_constructors_of_one_type_under_one_name_are_refused_either_way_round() {
mod common;
use std::path::{Path, PathBuf};
use std::process::Command;
}
}
}
}
}
}
