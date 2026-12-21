// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The refusals of the compiler of matches as data, over the harness's texts (the matches specification, 18.8, test 2). A RUNNER, not yet a pinned test: it does nothing unless
//! `ANTT_MATCHES_FX` names the folder of fixtures (harness/terms/fx) and the process runs under `ANTT_MATCHES=new`. For each fixture it checks Prelude.antt and src.antt as ONE text and
//! writes, to the file that `ANTT_MATCHES_OUT` names, one line of JSON: the fixture, and for each declaration that is not admitted its name, status, and each error's kind, code, words and
//! matter. Whoever runs it holds those to each fixture's meta.json.

use crate::session::{CheckOptions, check_file_with};

#[test]
fn the_harnesss_texts_with_what_each_refusal_holds() {
    let (Ok(fx), Ok(out)) = (
        std::env::var("ANTT_MATCHES_FX"),
        std::env::var("ANTT_MATCHES_OUT"),
    ) else {
        return;
    };
    let only = std::env::var("ANTT_MATCHES_ONLY").unwrap_or_default();
    let mut folders: Vec<_> = (std::fs::read_dir(&fx).expect("the fixtures"))
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.is_dir())
        .collect();
    folders.sort();
    let mut lines = String::new();
    for folder in folders {
        let name = folder
            .file_name()
            .expect("a name")
            .to_string_lossy()
            .into_owned();
        if !only.is_empty() && !only.split(',').any(|part| name.contains(part)) {
            continue;
        }
        let read = |file: &str| std::fs::read_to_string(folder.join(file)).unwrap_or_default();
        // one text: the second file's `use` lines name the first, which is no module here
        let src: String = read("src.antt")
            .lines()
            .filter(|l| !l.starts_with("use ") && !l.starts_with("from "))
            .map(|l| format!("{l}\n"))
