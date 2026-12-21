// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small texts, a rule or a corner each, in `tests/small_texts/`. A file holds several projects: a line `=== PATH` begins a file of one. The comment above a declaration
//! says what `antt report --allow-holes` answers: its status, and of a refusal the kind and perhaps the code. A declaration with no comment is admitted.

mod common;

use serde_json::Value;
use std::path::Path;
use std::process::Command;

macro_rules! packs {
    ($($name:ident)*) => {
        $(#[test]
        fn $name() {
            let pack = include_str!(concat!("small_texts/", stringify!($name), ".txt"));
            holds_its_marks(stringify!($name), pack);
        })*
    };
}

packs! { blanks congruence declarations found goals grind_found grind_more levels matches mended mixed names_and_calls tactics terms walked walked_further wider wider_still }

fn holds_its_marks(name: &str, pack: &str) {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .join(format!("antt-small-texts-{name}-{}", common::unique()));
    let files = (pack.split("=== ").skip(1)).map(|it| it.split_once('\n').expect("a path"));
    for (path, text) in files.clone() {
        let path = dir.join(path);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
    }
    let texts = files.filter(|it| it.0.ends_with(".antt"));
    let differ = Vec::from_iter(texts.flat_map(|(path, text)| differences(&dir, path, text)));
    std::fs::remove_dir_all(&dir).expect("the folder goes");
    assert!(differ.is_empty(), "in {name}.txt:\n{}", differ.join("\n"));
}

fn differences(dir: &Path, path: &str, text: &str) -> Vec<String> {
