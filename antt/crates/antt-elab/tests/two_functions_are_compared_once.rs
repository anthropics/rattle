// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call with more arguments than its body has λs goes through the call that the λs take.
//!
//! The shape of a proof. `own T1 x` and `own T2 x` differ in a field that `own` never reads, so their cases are
//! compared. The same two functions are met again at each place of a row, each time on another variable, and under a dimension.

use antt_elab::session::{Status, check_file};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Big : Type 0 where
  leaf : ℕ → Big
  b0 b1 b2 b3 : Big → Big → Big

data F : Type 0 where
  at : ℕ → F
  and : F → F → F
  ex : (Big → F) → F

record R : Type 0 where
  shown : ℕ → F
  hidden : ℕ

mod _ (T : R) where
  abbrev layer : F → F → F → F → F
  layer a b c d = and (and (T.shown zero) a) (and (and (T.shown zero) b) (and (and (T.shown zero) c) (and (T.shown zero) d)))

  abbrev c : F
  c = T.shown (suc zero)

  abbrev own : Big → F
  own (leaf x) = T.shown x
  own (b0 x y) = layer (own x) (own y) c c
  own (b1 x y) = layer c (own x) (own y) c
  own (b2 x y) = layer c c (own x) (own y)
