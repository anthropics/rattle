// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two calls whose arguments were found apart are unfolded where they stand, also when the walk along them outruns what one step decides
//! in place. Each `clause` takes a row whose `tag` it does not read, after seventy other arguments.
//! The false statements are core fixtures (`fixtures/reject/core`, `…TakenBackWalk…`): the elaborator would refuse them before the kernel.

use antt_elab::session::{Status, check_file};

/// The status and the kernel's steps of `H (spec r …) → H (spec r' …)`, where `r` and `r'` differ in `tag` and `spec` has `n` clauses.
fn checked(n: usize) -> (Status, u64) {
    let lead = 70;
    let names: String = (0..lead).map(|k| format!("u{k} ")).collect();
    let (types, given) = ("ℕ → ".repeat(lead), "v ".repeat(lead));
    let clauses: String = (0..n)
        .map(|k| {
            let number = format!("{}zero{}", "(suc ".repeat(k), ")".repeat(k));
            format!("both (clause Q {given}r {number}) (")
        })
        .collect();
    let close = ")".repeat(n);
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record Row : Type 0 where
  a : ℕ
  b : ℕ
  tag : ℕ

abbrev row : ℕ → ℕ → Row
