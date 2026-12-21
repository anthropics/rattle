// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: `rw` at a nest of calls of two `mutual` functions, each of which has fired a clause. The block's calls go one constructor down, so it is one eliminator.
//! Compiled through a memo, a stuck call holds its argument twice, and the cost doubles with each level of the nest.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev mutual
  ev : ℕ → ℕ
  ev zero = zero
  ev (suc n) = od n
  od : ℕ → ℕ
  od zero = suc zero
  od (suc n) = suc (ev n)

