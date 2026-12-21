// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call is remembered whatever the forms of its arguments: here one is a path.

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data B : Type 0 where
  yes no : B

abbrev both : B → B → B
both yes b = b
both no b = no

abbrev Loop : Type 0
Loop = (i : 𝕀) → B [ i = 0 ↦ yes | i = 1 ↦ yes ]

abbrev twice : ℕ → Loop → B
twice zero p = p 0
