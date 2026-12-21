// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: two spellings of a nest of stuck calls, of a function that recurses through `ℕ.rec_below`. A stuck call holds its argument twice, as what is eliminated and in the
//! memo, whose type is stuck too. Conversion must find the memo's judgment again in its record; else the cost doubles with each level of the nest. With it the cost grows about as the cube.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev h : ℕ → ℕ
h zero = zero
h (suc zero) = zero
h (suc (suc n)) = h n

same : (a : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ LEFT | i = 1 ↦ RIGHT ]
same a = λ _. RIGHT
";

