// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A cached declaration is used again only while all that its check read still holds. In each text
//! one match is admitted only because the record `⊤` has no fields: the index equation `g x = g y`
//! stands at a type with one element, and that alone discharges it. The function's type names `⊤`
//! only through a definition `T`. Then `⊤` is given a field; the texts of `T`, of `D` and of the
//! function stay, and the equation is stuck. Over the first version's cache the function must be
//! refused, as it is with no cache. Were the look into `⊤` not among its recorded reads, it would be
//! reused and the run would end at exit 0. (Who looked is not told apart here: the compiler of
//! matches asks whether the type has one element, and the kernel may ask the same of the term.)

mod common;

use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

const BEFORE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Two : Type 0 where\n  a : Two\n  b : Two\n\n";
const AFTER: &str = "\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\nabbrev T : Type 0\nT = ⊤\n\ndata D (g : Two → T) : T → Type 0 where\n  c : (x : Two) → D g (g x)\n\n";

fn text(field: bool, rest: &str) -> String {
    let field = if field { "  it : Two\n" } else { "" };
    format!("{BEFORE}record ⊤ : Type 0 where\n{field}{AFTER}{rest}")
}

/// `antt <command> src/F.antt` over `cache`, or with none: its exit code, standard output, and both
/// outputs together.
fn run(command: &str, dir: &Path, cache: Option<&Path>) -> (Option<i32>, String, String) {
    let mut c = Command::new(common::antt_program());
    c.current_dir(dir)
        .env_remove("ANTT_CACHE_DEBUG")
        .arg(command);
    match cache {
        Some(cache) => c.env("ANTT_CACHE_DIR", cache),
        None => c.arg("--no-cache"),
    };
    let out = c.arg("src/F.antt").output().expect("antt runs");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let said = format!("{stdout}{}", String::from_utf8_lossy(&out.stderr));
    (out.status.code(), stdout, said)
}

/// `antt report` over `cache`: its exit code, and each declaration's name, status, and whether it
/// was taken from the cache.
fn report(dir: &Path, cache: &Path) -> (Option<i32>, Vec<(String, String, bool)>) {
    let (code, stdout, said) = run("report", dir, Some(cache));
    let v: Value = serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("{e}: {said}"));
    let declarations = v["declarations"].as_array().expect("declarations");
    let word = |d: &Value, key: &str| d[key].as_str().expect("a word").to_string();
    let rows = (declarations.iter())
        .map(|d| {
            (
                word(d, "name"),
                word(d, "status"),
                d["reused"].as_bool().expect("reused"),
            )
        })
        .collect();
    (code, rows)
}

/// The steps: the first version is admitted into an empty cache, and over that cache all of it is
/// reused, `refused` too. With the field, over that cache: exactly `refused` are rejected, none of
/// them reused, while `Vec` is; `check` agrees, over the cache and with none. The first version
/// again is admitted.
fn refused_once_the_record_has_a_field(test: &str, rest: &str, refused: &[&str]) {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!(
            "antt-cli-clause-reads-{test}-{}",
            std::process::id()
        ));
    let _ = std::fs::remove_dir_all(&dir);
    let cache = dir.join("cache");
    std::fs::create_dir_all(&cache).expect("a directory");
    std::fs::create_dir_all(dir.join("src")).expect("a directory");
    common::write(dir.join("antt-project.json"), r#"{"name":"t"}"#).expect("a project file");
    let write =
        |field: bool| common::write(dir.join("src/F.antt"), text(field, rest)).expect("a file");
    let check = |cache: Option<&Path>| {
        let (code, _, said) = run("check", &dir, cache);
        (code, said)
    };

    write(false);
    let (code, said) = check(Some(&cache));
    assert_eq!(
        code,
        Some(0),
        "the first version, into an empty cache: {said}"
