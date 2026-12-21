// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guards for `hcom`: at a record nested in its own first field, and round a closed unary number.

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record Pair (A B : Type 0) : Type 0 where
  fst : A
  snd : B

abbrev Nest : ℕ → Type 0
Nest zero = ℕ
Nest (suc n) = Pair (Nest n) ℕ

abbrev nest : (n : ℕ) → Nest n
nest zero = zero
nest (suc n) = record { fst = nest n; snd = zero }

abbrev first : (n : ℕ) → Nest n → ℕ
first zero x = x
first (suc n) x = first n x.fst

abbrev wrapped : ℕ → ℕ
wrapped zero = zero
wrapped (suc n) = hcom 0 1 (suc (wrapped n)) [ ]

