// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A declaration in a `mod _` block is elaborated under the block's parameters, which are bound as the first entries of its
//! context, once.

use antt_elab::session::{Status, check_file};

/// The elaboration steps of `g`, which mentions none of the `parameters` of the block that it stands in.
fn steps_under(parameters: usize) -> u64 {
    let header: Vec<String> = (0..parameters)
        .map(|i| format!("(a{i} : F zero)"))
        .collect();
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

F : ℕ → Type 0
F n = ℕ

