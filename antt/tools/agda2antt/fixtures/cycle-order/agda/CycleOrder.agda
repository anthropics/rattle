





  mid : ℕ
  mid = go f n
  step : ℕ
  step = pick mid typed
  typed : mid ≡ mid
  typed = refl
  where
-- 'go' and its where-helpers are one cycle that the converter keeps as holes, and 'typed's type
-- Copyright 2026 Anthropic PBC
-- names its sibling 'mid': see ../README.md.
-- SPDX-License-Identifier: Apache-2.0
go (suc (suc f)) n = step
go (suc zero)    n = n
go : ℕ → ℕ → ℕ
go zero          n = n
module CycleOrder where
open import Base
pick : (m : ℕ) → m ≡ m → ℕ
pick m _ = m
