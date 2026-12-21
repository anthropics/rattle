// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The question whether a clause holds costs little where its right side is an `rw` or a `simp`.

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Side : Type 0 where
  left right : Side

f : ℕ → ℕ
f n = n

record R0 (a : ℕ) : Type 0 where
  same : Path ℕ (f a) (f a)

";

/// The kernel's steps for clauses that rewrite in a nest of records and functions of the given depth, two of them after a step by `↔`.
fn steps(depth: usize) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let level = |k: usize| {
            let below = k - 1;
