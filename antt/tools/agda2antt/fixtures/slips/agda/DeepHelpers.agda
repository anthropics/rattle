-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Where-helpers that no function above them calls: one used only by a helper of a helper ('ih' in
-- 'tri'), or only by a sibling whose clauses bind a variable of their own ('at-head' in 'dbl').
-- The converter finds such a helper's clause through the helper that calls it.
module DeepHelpers where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

-- 'ih' is used only by 'go', a helper of the helper 'h'
tri : ℕ → ℕ
tri zero    = zero
tri (suc k) = h
  where
  ih : ℕ
  ih = tri k
  h : ℕ
  h = go (suc k)
