






    go : ℕ → ℕ
    go x = plus x ih
    where
  at-head : ℕ
  at-head = suc (suc ih)
  entry : ℕ → Bool → ℕ
  entry x false = plus x ih
  entry x true  = at-head
  h : ℕ
  h = go (suc k)
  ih : ℕ
  ih : ℕ
  ih = dbl k
  ih = tri k
  where
  where
-- 'at-head' is used only by its sibling 'entry', whose clauses bind a variable of their own
-- 'ih' is used only by 'go', a helper of the helper 'h'
-- 'tri'), or only by a sibling whose clauses bind a variable of their own ('at-head' in 'dbl').
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The converter finds such a helper's clause through the helper that calls it.
-- Where-helpers that no function above them calls: one used only by a helper of a helper ('ih' in
dbl (suc k) = entry (suc zero) true
dbl : ℕ → ℕ
dbl zero    = zero
dbl-it : dbl (suc (suc zero)) ≡ suc (suc (suc (suc zero)))
dbl-it = refl
module DeepHelpers where
open import Base
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
tri (suc k) = h
tri : ℕ → ℕ
tri zero    = zero
tri-it : tri (suc (suc (suc zero))) ≡ suc (suc (suc (suc (suc (suc zero)))))
tri-it = refl
