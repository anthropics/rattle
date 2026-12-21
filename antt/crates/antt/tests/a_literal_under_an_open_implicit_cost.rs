// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a record literal whose fields take apart a variable at a type that computes from the call's implicit costs about what it costs with the
//! implicit written.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data ⊤ : Type 0 where
  tt : ⊤

abbrev Tup : ℕ → Type 0
Tup zero = ⊤
Tup (suc n) = ℕ × Tup n

data Is (a : ℕ) : ℕ → Type 0 where
  is : Is a a

data Kind (n : ℕ) : Type 0 where
  kind : Kind n

abbrev id : ℕ → ℕ
id zero = zero
id (suc n) = suc (id n)

record Valued (n : ℕ) : Type 0 where
  at : Tup n → ℕ
LAWS
abbrev lawful : {n : ℕ} → (Y : Valued n) → ((κs : Tup n) → Is (Y.at κs) (Y.at κs)) → Kind n
lawful Y _ = kind

abbrev keep : (a : ℕ) → Is (id a) (id a) → ℕ → ℕ
keep a _ b = b

