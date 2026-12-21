






            .and_then(|it| lines[it].strip_prefix("-- "));
            .checked_sub(1)
            continue;
            continue;
            differ.push(format!("{path} {name}: {mark} => {got} {summary}"));
            holds_its_marks(stringify!($name), pack);
            let (got, summary) = (got.join(" "), &no["summary"]);
            let pack = include_str!(concat!("small_texts/", stringify!($name), ".txt"));
        $(#[test]
        .arg(dir.join(path))
        .args(["report", "--allow-holes"])
        .env("ANTT_CACHE_DIR", dir.join("cache"))
        .expect("antt runs");
        .join(format!("antt-small-texts-{name}-{}", common::unique()));
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .output()
        // (of several on one line, the first is the one that is written there)
        fn $name() {
        if !got.starts_with(&marked) || marked.len() < got.len().min(2) {
        if name.contains('@') || std::mem::replace(&mut met[line], true) {
        let (mark, no) = (above.unwrap_or("admitted"), &d["errors"][0]);
        let above = line
        let got = Vec::from_iter(words.into_iter().filter_map(Value::as_str));
        let marked = Vec::from_iter(mark.split(' '));
        let name = d["name"].as_str().expect("a name");
        let path = dir.join(path);
        let said = String::from_utf8_lossy(&out.stderr);
        let Some(line) = d["span"]["start"][0].as_u64().map(|it| it as usize - 1) else {
        let words = [&d["status"], &no["kind"], &no["matter"]["code"]];
        return vec![format!("{path}: no report: {said}")];
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
        }
        }
        })*
        };
    ($($name:ident)*) => {
    assert!(differ.is_empty(), "in {name}.txt:\n{}", differ.join("\n"));
    differ
    differ.extend(stopped.map(|it| format!("{path}: stopped: {}", it["message"])));
    differ.extend(unmet.map(|it| format!("{path}: no report of `{}`", lines[it])));
    for (path, text) in files.clone() {
    for d in report["declarations"].as_array().expect("a list") {
    let caught = report["caught"].as_array().expect("a list");
    let differ = Vec::from_iter(texts.flat_map(|(path, text)| differences(&dir, path, text)));
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let files = (pack.split("=== ").skip(1)).map(|it| it.split_once('\n').expect("a path"));
    let lines = Vec::from_iter(text.lines().map(str::trim));
    let mut differ = Vec::from_iter(caught.iter().map(|it| format!("{path}: caught {it}")));
    let mut met = vec![false; lines.len()];
    let Ok(report) = serde_json::from_slice::<Value>(&out.stdout) else {
    let out = Command::new(common::antt_program())
    let stopped = Some(&report["stopped"]).filter(|it| !it.is_null());
    let texts = files.filter(|it| it.0.ends_with(".antt"));
    let unmet = (1..lines.len()).filter(|&it| lines[it - 1].starts_with("-- ") && !met[it]);
    std::fs::remove_dir_all(&dir).expect("the folder goes");
    }
    }
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! says what `antt report --allow-holes` answers: its status, and of a refusal the kind and perhaps the code. A declaration with no comment is admitted.
//! Small texts, a rule or a corner each, in `tests/small_texts/`. A file holds several projects: a line `=== PATH` begins a file of one. The comment above a declaration
fn differences(dir: &Path, path: &str, text: &str) -> Vec<String> {
fn holds_its_marks(name: &str, pack: &str) {
macro_rules! packs {
mod common;
packs! { blanks congruence declarations found goals grind_found grind_more levels matches mended mixed names_and_calls tactics terms walked walked_further wider wider_still }
use serde_json::Value;
use std::path::Path;
use std::process::Command;
}
}
}
