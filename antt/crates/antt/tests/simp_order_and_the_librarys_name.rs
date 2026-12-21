// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `simp` applies a law that permutes its variables only where that makes the term smaller in an order of its own, which tells
//! two definitions of one size apart by name (docs/elaborator/s4-bidirectional-rules.md §4.13). A kernel name begins with its
//! library's name, which the project file gives. What `simp` does must not turn on that name.

mod common;

use std::path::PathBuf;
use std::process::Command;

const BASE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

pub c : ℕ → ℕ
c n = n
";

/// The status with which `antt check` ends on a text of the library `t` that sorts `p a + c a`, where `p` is its own and `c` is of
/// another library, named `other`.
fn checked(other: &str) -> Option<i32> {
