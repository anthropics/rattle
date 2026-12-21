-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Named modules that nothing else in the file needs.
module Above where

open import Base hiding (one)

step : ℕ
step = two

module Scale where
  data Size : Set where
    small large : Size

  weight : Size → ℕ
  weight small = step
  weight large = plus step three

  module Deep where
    nested : ℕ
    nested = suc (weight large)

