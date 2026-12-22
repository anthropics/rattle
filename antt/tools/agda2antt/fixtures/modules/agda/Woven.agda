








  a = between
  a = Mark
  a = n
  a = one
  a b c : Tag
  a b c : ℕ
  a b c : ℕ
  a b c : ℕ
  b = a
  b = suc a
  b = suc a
  b = suc n
  c = b
  c = Second.c
  c = suc b
  c = suc b
  Mark : Tag
  module parts where
-- Copyright 2026 Anthropic PBC
-- Named modules that cannot be antt modules.
-- SPDX-License-Identifier: Apache-2.0
between : ℕ
between = First.b
data Tag : Set where
module First where
module Mark where
module Second where
module Woven where
open import Base
parts : ℕ → ℕ
parts n = plus a (plus b c)
parts-is : parts one ≡ plus three (plus two two)
parts-is = refl
