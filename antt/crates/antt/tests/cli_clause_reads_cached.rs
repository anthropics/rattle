













                d["reused"].as_bool().expect("reused"),
                word(d, "name"),
                word(d, "status"),
            "antt-cli-clause-reads-{test}-{}",
            (
            )
            .all(|(_, status, reused)| status == "admitted" && *reused),
            .args(["report", "--no-cache", "src/F.antt"])
            .current_dir(&dir)
            .env("ANTT_MATCHES_STATES", asked)
            .env("ANTT_MATCHES_STATES_WRONG", "1")
            .expect("antt runs");
            .output()
            assert!(status == "rejected" && !reused, "{name}: {rows:?}");
            std::process::id()
        "abbrev f : (g : Two → T) (y : Two) → D g (g y) → Two\nf g y (c x) = x\n",
        "alone",
        "block",
        "mutual\n  data VT : Type 0 where\n    tl : VT\n    tn : VF → VT\n  data VF : Type 0 where\n    fl : VF\n    fn : VT → VF\n\nabbrev mutual\n  mT : (g : Two → T) → VT → (y : Two) → D g (g y) → Two\n  mT g tl = hh\n    where\n      hh : (y : Two) → D g (g y) → Two\n      hh y (c x) = x\n  mT g (tn q) = mF g q\n  mF : (g : Two → T) → VF → (y : Two) → D g (g y) → Two\n  mF g fl = λ y d. a\n  mF g (fn q) = mT g q\n",
        "the first version over its own cache is not all reused: {rows:?}"
        "the first version's cache was not in use: {rows:?}"
        "the first version, into an empty cache: {said}"
        &["f"],
        &["mT", "mF"],
        ("antt-project.json", r#"{"name":"l"}"#),
        ("src/F.antt", &text),
        ("src/Lib.antt", "mod F\n"),
        (code, said)
        ));
        .arg(command);
        .collect();
        .collect();
        .env_remove("ANTT_CACHE_DEBUG")
        .filter(|(_, status, _)| status != "admitted")
        .join(format!(
        .join(format!("antt-cli-clauses-unchecked-{}", std::process::id()));
        .map(|(name, ..)| name.as_str())
        .map(|d| {
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .map_or_else(std::env::temp_dir, PathBuf::from)
        [0, 1].map(|_| plain["declarations"][2]["steps"].clone())
        assert_eq!(v["verdict"], "accepted");
        code,
        common::write(dir.join(file), text).expect("a file");
        if refused.contains(&name.as_str()) {
        let (code, _, said) = run("check", &dir, cache);
        let out = Command::new(common::antt_program())
        let v: Value = serde_json::from_slice(&out.stdout).expect("a report");
        None => c.arg("--no-cache"),
        rows.contains(&("Vec".to_string(), "admitted".to_string(), true)),
        rows.iter()
        Some(0),
        Some(cache) => c.env("ANTT_CACHE_DIR", cache),
        steps,
        v["declarations"][2]["steps"].clone()
        |field: bool| common::write(dir.join("src/F.antt"), text(field, rest)).expect("a file");
        }
        })
    (code, rows)
    (out.status.code(), stdout, said)
    );
    );
    );
    );
    );
    );
    // (`Vec` stands after the record and reads nothing of it)
    ] {
    assert!(
    assert!(
    assert_eq!(
    assert_eq!(
    assert_eq!(code, Some(0), "the first version again: {said}");
    assert_eq!(code, Some(0), "{rows:?}");
    assert_eq!(code, Some(1), "by `check`, after the report: {said}");
    assert_eq!(code, Some(1), "over the first version's cache: {rows:?}");
    assert_eq!(code, Some(1), "with no cache: {said}");
    assert_eq!(not_admitted, refused, "{rows:?}");
    c.current_dir(dir)
    common::write(dir.join("antt-project.json"), r#"{"name":"t"}"#).expect("a project file");
    for (file, text) in [
    for (name, status, reused) in &rows {
    format!("{BEFORE}record ⊤ : Type 0 where\n{field}{AFTER}{rest}")
    let (code, rows) = report(&dir, &cache);
    let (code, rows) = report(&dir, &cache);
    let (code, said) = check(None);
    let (code, said) = check(Some(&cache));
    let (code, said) = check(Some(&cache));
    let (code, said) = check(Some(&cache));
    let (code, stdout, said) = run("report", dir, Some(cache));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let cache = dir.join("cache");
    let check = |cache: Option<&Path>| {
    let declarations = v["declarations"].as_array().expect("declarations");
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let field = if field { "  it : Two\n" } else { "" };
    let mut c = Command::new(common::antt_program());
    let not_admitted: Vec<&str> = (rows.iter())
    let out = c.arg("src/F.antt").output().expect("antt runs");
    let plain: Value = serde_json::from_str(&run("report", &dir, None).1).expect("a report");
    let rows = (declarations.iter())
    let said = format!("{stdout}{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let steps = ["none", "after"].map(|asked| {
    let text = format!("{BEFORE}f : ℕ → ℕ\nf zero = zero\nf (suc n) = f n\n");
    let v: Value = serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("{e}: {said}"));
    let word = |d: &Value, key: &str| d[key].as_str().expect("a word").to_string();
    let write =
    match cache {
    refused_once_the_record_has_a_field(
    refused_once_the_record_has_a_field(
    std::fs::create_dir_all(&cache).expect("a directory");
    std::fs::create_dir_all(dir.join("src")).expect("a directory");
    std::fs::create_dir_all(dir.join("src")).expect("a directory");
    write(false);
    write(false);
    write(true);
    }
    }
    });
    };
    };
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A cached declaration is used again only while all that its check read still holds. In each text
//! function stay, and the equation is stuck. Over the first version's cache the function must be
//! matches asks whether the type has one element, and the kernel may ask the same of the term.)
//! one match is admitted only because the record `⊤` has no fields: the index equation `g x = g y`
//! only through a definition `T`. Then `⊤` is given a field; the texts of `T`, of `D` and of the
//! refused, as it is with no cache. Were the look into `⊤` not among its recorded reads, it would be
//! reused and the run would end at exit 0. (Who looked is not told apart here: the compiler of
//! stands at a type with one element, and that alone discharges it. The function's type names `⊤`
/// `antt <command> src/F.antt` over `cache`, or with none: its exit code, standard output, and both
/// `antt report` over `cache`: its exit code, and each declaration's name, status, and whether it
/// again is admitted.
/// No variable switches the check of the written clauses off, so what a run caches under the one that did was checked.
/// outputs together.
/// reused, `refused` too. With the field, over that cache: exactly `refused` are rejected, none of
/// The steps: the first version is admitted into an empty cache, and over that cache all of it is
/// them reused, while `Vec` is; `check` agrees, over the cache and with none. The first version
/// was taken from the cache.
const AFTER: &str = "\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\nabbrev T : Type 0\nT = ⊤\n\ndata D (g : Two → T) : T → Type 0 where\n  c : (x : Two) → D g (g x)\n\n";
const BEFORE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Two : Type 0 where\n  a : Two\n  b : Two\n\n";
fn a_cached_function_is_refused_once_the_record_its_clause_rests_on_has_a_field() {
fn no_variable_leaves_the_clauses_unchecked() {
fn refused_once_the_record_has_a_field(test: &str, rest: &str, refused: &[&str]) {
fn report(dir: &Path, cache: &Path) -> (Option<i32>, Vec<(String, String, bool)>) {
fn run(command: &str, dir: &Path, cache: Option<&Path>) -> (Option<i32>, String, String) {
fn so_is_a_where_bound_helper_in_a_mutual_block() {
fn text(field: bool, rest: &str) -> String {
mod common;
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;
}
}
}
}
}
}
}
