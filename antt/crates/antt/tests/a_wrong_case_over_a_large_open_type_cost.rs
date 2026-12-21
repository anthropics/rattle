// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: an `elim` of a hypothesis whose type is small in memory and doubles, written out, through a blank that is solved later. The compiler of
//! matches must come to the wrong case without writing that type out; else the declaration stops at the step limit, and its mistake is not told.

use antt_elab::elab::error::ElabErrorKind;
use antt_elab::session::{CheckOptions, check_file_with};

const TEXT: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tr : Type 0 where
  node : Tr → Tr → Tr

data P : Tr → Type 0 where
  mkP : (s : Tr) → P s

data Pin : (Tr → Tr → Tr) → Type 0 where
  pin : (f : Tr → Tr → Tr) → Pin f

