// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! To read a blank's candidate with definitions unfolded takes a few times as long as to read it
//! folded, however deep it is. Nothing in the unifier's scan counts a step, so no limit ends a slow one,
//! and only time shows it. Linux only: each run is bounded by `ulimit -v` and `timeout`.
#![cfg(target_os = "linux")]

mod common;

use std::path::Path;
use std::process::Command;

/// How many times as long the wrapped chain may take at [`DEPTH`]. A scan in proportion to the depth
/// takes a few times as long; one that walks the rest of the chain at every node, some thirty.
const MOST: f64 = 18.0;

const DEPTH: usize = 8_000;

/// [`DEPTH`] eliminations, each the scrutinee of the next, stuck on `bottom`. Wrapped in `const · n0`
/// it shows the unifier an occurrence of the blank that it is solving, so that it reads the
/// candidate again with definitions unfolded. All else is the same with and without the wrap.
fn chain(bottom: &str, before: &str, after: &str, wrapped: bool) -> String {
    let links = format!(
        "{}{bottom}{}",
        "(pick ".repeat(DEPTH),
        " zero)".repeat(DEPTH)
    );
    let candidate = if wrapped {
        format!("(const {links} n0)")
    } else {
        links
    };
    format!(
        "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data P : ℕ → Type 0 where
  mk : (k : ℕ) → P k

abbrev pick : ℕ → ℕ → ℕ
pick zero a = zero
pick (suc n) a = a

abbrev const : ℕ → ℕ → ℕ
const a b = a

abbrev c : ℕ → ℕ
c v =
  let n0 : ℕ = _ in
{before}  let q : P n0 = mk (suc {candidate}) in
{after}  zero
"
    )
}

/// The user and system seconds of `antt report` on `text`.
fn processor_seconds(text: &Path) -> f64 {
    let run = format!(
        "ulimit -v 16000000; timeout 300 '{}' report --no-cache '{}' > /dev/null; echo $?; times",
        common::antt_program(),
        text.display()
    );
