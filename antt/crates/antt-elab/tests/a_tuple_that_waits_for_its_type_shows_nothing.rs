// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tuple whose type is not yet determined is put off until the rest of the call is read, and tried again. The refusal
//! of such a try shows no type, so none is read in order to be shown.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The elaboration steps of `f`, which is admitted. Under twelve doublings it calls `memd x₁₂ ARGUMENT (λ z (p : ℕ × ℕ). zero)`. The argument is checked
/// against `?A x₁₂`, which only the last argument determines, and `x₁₂`, written out, is a tree of 2¹² leaves.
fn steps_with(before: &str, argument: &str) -> u64 {
    let doublings: Vec<String> = (1..=12)
        .map(|k| format!("  let x{k} = dup x{} in\n", k - 1))
        .collect();
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev dup : {{A : Type 0}} → A → A × A
dup x = (x , x)

abbrev memd : {{Y : Type 0}} {{A : Y → Type 0}} (y : Y) → A y → ((z : Y) → A z → ℕ) → ℕ
memd y x s = zero

f : ℕ → ℕ
f a =
