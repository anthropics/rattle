// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursion over shared data costs its nodes, not its paths, in an indexed family too.

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bit : Type 0 where
  off on : Bit

data Tree : ℕ → Type 0 where
  leaf : Bit → Tree zero
  node : {n : ℕ} → Tree n → Tree n → Tree (suc n)

abbrev both : Bit → Bit → Bit
both off b = off
both on b = b

abbrev all : {n : ℕ} → Tree n → Bit
all (leaf b) = b
all (node l r) = both (all l) (all r)

abbrev other : {n : ℕ} → Tree n → Bit
other (leaf b) = off
other (node l r) = both (other l) (other r)

abbrev full : (n : ℕ) → Tree n
full zero = leaf on
