// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call of a tactic whose work runs away ends in words, through the built binary: the declaration is refused, the
//! exit status is 1 and not 3, nothing speaks of a limit of the run's, and a larger step limit changes nothing.

mod common;

use std::path::PathBuf;
use std::process::Command;

const TEXT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
    abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
    abbrev many : ℕ\nmany = MANY\n\n\
    abbrev spin : ℕ → ℕ\nspin zero = suc zero\nspin (suc n) = spin n\n\n\
    data Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q (suc n)\n\n\
    q-suc : (n : ℕ) → Q (suc n)\nq-suc n = q n\n\n\
    runs-away : Q (spin many)\nruns-away = search q-suc\n\n\
    of-type : (A : Type 0) → A → A\nof-type A a = a\n\n\
    the-inner-call : Q (spin many)\nthe-inner-call = search (of-type (Q (spin many)) (search q-suc))\n\n\
    after-it : ℕ\nafter-it = zero\n";

fn check(tag: &str, flags: &[&str]) -> (Option<i32>, String) {
    check_with(tag, flags, "")
}

fn check_with(tag: &str, flags: &[&str], more: &str) -> (Option<i32>, String) {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-breaks-off-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("Away.antt");
    // 2 ^ 27
    let many = format!("{}suc zero{}", "dbl (".repeat(27), ")".repeat(27));
    common::write(&file, TEXT.replace("MANY", &many) + "\n" + more).unwrap();
    let out = Command::new(common::antt_program())
        .args(["check", "--no-cache"])
        .args(flags)
        .arg(&file)
        .output()
        .expect("antt runs");
    std::fs::remove_dir_all(&dir).ok();
    let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    (out.status.code(), said.into_owned())
}

#[test]
fn it_is_refused_in_words_at_every_step_limit() {
    for (tag, flags) in [
        ("default", &[][..]),
        ("more-room", &["--step-limit", "200000000"][..]),
    ] {
        let (code, out) = check(tag, flags);
        assert_eq!(code, Some(1), "{tag}: {out}");
        assert!(
            out.contains("TacticRefused: in `runs-away`")
                && out.contains("`search` broke off: the call's work took more than 10000000 steps, not counting the elaboration of the terms that you wrote inside the call.")
                && out.contains("It stopped while deciding whether the hypotheses and `search`'s list `q-suc` prove the goal.")
                && out.contains("No `--step-limit` changes this count")
                && out.contains("give the call less to do: list the lemma that is meant, state the step in between, or write the term"),
            "{tag}: {out}"
        );
        for not_said in [
            "ResourceLimit",
            "could not tell",
            "verdict step-limit",
            "internal",
        ] {
            assert!(!out.contains(not_said), "{tag}: {not_said}: {out}");
        }
        assert!(out.contains("2 rejected"), "{tag}: {out}");
        // A call inside a call's text: the inner one broke off, and the refusal stands at its place.
        let (n, line) = (TEXT.lines().enumerate())
            .find(|(_, line)| line.starts_with("the-inner-call = "))
            .expect("the line is there");
        let column = line.find("(search q-suc)").expect("the inner call") + 2;
        let place = format!(
            "Away.antt:{}:{column}: TacticRefused: in `the-inner-call`",
