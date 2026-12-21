// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Four faults that the compiler of matches cured, held through the built binary.

mod common;

use std::path::PathBuf;
use std::process::Command;

const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

/// Runs `antt args… --no-cache file after…` in a fresh project of one library, `lib`, that holds `files`: whether it exits 0, and its standard output.
/// `tag` names the folder, so each call has its own: the tests run in parallel.
fn antt(
    tag: &str,
    files: &[(&str, &str)],
    args: &[&str],
    file: &str,
    after: &[&str],
) -> (bool, String) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("cured-by-matches-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let project = r#"{ "name": "lib", "src": "." }"#;
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let out = Command::new(common::antt_program())
        .args(args)
        .arg("--no-cache")
        .arg(dir.join(file))
        .args(after)
        .output()
        .expect("antt runs");
    let _ = std::fs::remove_dir_all(&dir);
    (out.status.success(), String::from_utf8(out.stdout).unwrap())
}

fn report(tag: &str, files: &[(&str, &str)], flags: &[&str], file: &str) -> serde_json::Value {
    let args: Vec<&str> = ["report"].iter().chain(flags).copied().collect();
    serde_json::from_str(&antt(tag, files, &args, file, &[]).1).expect("a report")
}

fn declaration<'r>(report: &'r serde_json::Value, name: &str) -> &'r serde_json::Value {
    (report["declarations"].as_array().unwrap().iter())
        .find(|d| d["name"].as_str().unwrap().rsplit('.').next() == Some(name))
        .expect("the declaration is reported")
}

/// The kind and the words of the first error of `name`.
fn refusal(report: &serde_json::Value, name: &str) -> (String, String) {
    let error = &declaration(report, name)["errors"][0];
    let text = |key: &str| error[key].as_str().unwrap().to_owned();
    (text("kind"), text("message"))
}

/// A known fault: the goal had a computed form that wrote the inner match out as a raw `elim`, and said no more than the stated type.
#[test]
fn a_goal_at_a_match_two_deep_that_fired_once_has_no_raw_computed_form() {
    let text = format!(
        "{NAT}data L : Type 0 where
  nil : L
  cons : ℕ → L → L

abbrev stars : L → ℕ
stars nil = zero
stars (cons c nil) = c
stars (cons c (cons d g)) = suc (stars (cons d g))

squeeze : L → L
squeeze g = g

data P : ℕ → Type 0 where
  p : (n : ℕ) → P n

goal : (c : ℕ) (g : L) → P (stars (cons c (squeeze g)))
goal c g = ?

control : (c : ℕ) → P (stars (cons c nil))
control c = ?
"
    );
    let report = report(
        "goal",
        &[("Lib.antt", &text)],
        &["--allow-holes"],
        "Lib.antt",
    );
    let goal = &declaration(&report, "goal")["goals"][0];
    assert_eq!(goal["goal"]["glued"], "P (stars (cons c (squeeze g)))");
    assert!(goal["computed"].is_null(), "{goal}");
    // a goal that does compute shows what it computes to
    let control = &declaration(&report, "control")["goals"][0];
    assert!(control.to_string().contains("P c"), "{control}");
    assert!(control.get("computed").is_some(), "{control}");
}

/// A known fault: the call two constructors down got a vaguer refusal than the call one down.
#[test]
fn an_unfold_over_a_recursive_call_gets_one_refusal_however_deep_the_call() {
    let text = format!(
        "{NAT}infixl 6 ◌+◌
◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

t : ℕ → ℕ
t zero = zero
t (suc zero) = zero
t (suc (suc n)) = unfold ◌+◌ in (zero + t n)

u : ℕ → ℕ
u zero = zero
