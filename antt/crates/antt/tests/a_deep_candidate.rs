











            "stuck on {bottom}: read folded {folded:.2} s; read unfolded too {unfolded:.2} s; {:.1} times",
            // (the smaller of two: other work on the machine only ever adds)
            common::write(&text, chain(bottom, before, after, wrapped)).expect("written");
            let text = dir.join(format!("chain-{bottom}-{wrapped}.antt"));
            processor_seconds(&text).min(processor_seconds(&text))
            unfolded / folded
            wrong.push(line);
         candidate (Scan::go) walk down the rest of the chain at every node?\n{}",
         unifier has to read it with definitions unfolded. Does something in its scan of a \
        "  let n1 : ℕ = _ in\n",
        "  let z : P n1 = mk zero in\n",
        " zero)".repeat(DEPTH)
        "(pick ".repeat(DEPTH),
        "A chain of {DEPTH} stuck eliminations takes over {MOST} times as long to check when the \
        "data ℕ : Type 0 where
        "n1",
        "ulimit -v 16000000; timeout 300 '{}' report --no-cache '{}' > /dev/null; echo $?; times",
        "{}: antt did not accept it",
        "{}{bottom}{}",
        );
        .arg("-c")
        .arg(run)
        .expect("sh runs");
        .expect("the children's times")
        .nth(1)
        .output()
        .split_whitespace())
        common::antt_program(),
        format!("(const {links} n0)")
        if unfolded > MOST * folded {
        let (folded, unfolded) = (took(false), took(true));
        let (m, s) = (t.trim_end_matches('s').split_once('m')).expect("minutes and seconds");
        let line = format!(
        let took = |wrapped: bool| {
        lines.next(),
        links
        m.parse::<f64>().expect("minutes") * 60.0 + s.parse::<f64>().expect("seconds")
        println!("{line}");
        Some("0"),
        text.display()
        text.display()
        wrong.is_empty(),
        wrong.join("\n")
        }
        };
    (lines
    )
    );
    );
    );
    );
    );
    .map(|t| {
    .sum()
    // (stuck on another blank, which is decided afterward; stuck on nothing that can be solved)
    // (the shell's own times, then its children's: `0m1.234s 0m0.056s`)
    assert!(
    assert_eq!(
    common::scratch_project(&dir);
    for (bottom, before, after) in [blank, ("v", "", "")] {
    format!(
    let _ = std::fs::remove_dir_all(&dir);
    let blank = (
    let candidate = if wrapped {
    let dir = std::env::temp_dir().join(format!("antt-a-deep-candidate-{}", std::process::id()));
    let links = format!(
    let mut lines = said.lines();
    let mut wrong = Vec::new();
    let out = Command::new("sh")
    let run = format!(
    let said = String::from_utf8_lossy(&out.stdout);
    std::fs::create_dir_all(&dir).expect("a directory");
    }
    } else {
    })
    };
  let n0 : ℕ = _ in
  mk : (k : ℕ) → P k
  suc : ℕ → ℕ
  zero : ℕ
"
#![cfg(target_os = "linux")]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and only time shows it. Linux only: each run is bounded by `ulimit -v` and `timeout`.
//! folded, however deep it is. Nothing in the unifier's scan counts a step, so no limit ends a slow one,
//! To read a blank's candidate with definitions unfolded takes a few times as long as to read it
/// [`DEPTH`] eliminations, each the scrutinee of the next, stuck on `bottom`. Wrapped in `const · n0`
/// candidate again with definitions unfolded. All else is the same with and without the wrap.
/// How many times as long the wrapped chain may take at [`DEPTH`]. A scan in proportion to the depth
/// it shows the unifier an occurrence of the blank that it is solving, so that it reads the
/// takes a few times as long; one that walks the rest of the chain at every node, some thirty.
/// The user and system seconds of `antt report` on `text`.
abbrev c : ℕ → ℕ
abbrev const : ℕ → ℕ → ℕ
abbrev pick : ℕ → ℕ → ℕ
c v =
const a b = a
const DEPTH: usize = 8_000;
const MOST: f64 = 18.0;
data P : ℕ → Type 0 where
fn a_deep_candidate_read_unfolded_takes_a_few_times_as_long_as_read_folded() {
fn chain(bottom: &str, before: &str, after: &str, wrapped: bool) -> String {
fn processor_seconds(text: &Path) -> f64 {
mod common;
pick (suc n) a = a
pick zero a = zero
use std::path::Path;
use std::process::Command;
{after}  zero
{before}  let q : P n0 = mk (suc {candidate}) in
}
}
}
