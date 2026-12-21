







      N k : ℕ
    field
  agda2antt-modules : ℕ
  agda2antt-modules = R.N p
  p : R
  p = record { N = T ; k = one }
  record R : Set where
  x = one
  x y z : ℕ
  y = suc x
  z = suc y
-- Copyright 2026 Anthropic PBC
-- Names that are spelled like a module, or like the antt library.
-- SPDX-License-Identifier: Apache-2.0
module N where
module Namesakes where
module T where
open import Base
T : ℕ
T = two
u : ℕ
u = suc N.agda2antt-modules
