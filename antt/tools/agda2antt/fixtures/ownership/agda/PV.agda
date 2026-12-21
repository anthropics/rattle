



  one : ℕ → T
  two : ℕ → ℕ → T
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
data T : Set where
module PV (n : ℕ) where
open import Base
snd (one a) = a
snd (two a b) = b
snd : T → ℕ
