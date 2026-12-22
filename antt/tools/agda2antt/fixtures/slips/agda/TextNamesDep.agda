







    a : ℕ
    b : ℕ
  constructor mk
  field
-- Copyright 2026 Anthropic PBC
-- like the binder of a record pattern
-- like the name of the 'let' that an applied pattern λ writes
-- like the named hypothesis of f's where-helper, and of size's recursive field
-- names for TextNames to import: each is spelled like a name the converter writes as text
-- SPDX-License-Identifier: Apache-2.0
e : ℕ
e = suc zero
f′ : ℕ
f′ = suc (suc (suc zero))
hᴰ : ℕ → ℕ
hᴰ n = suc (suc (suc n))
module TextNamesDep where
open import Base
plus (suc n) m = suc (plus n m)
plus : ℕ → ℕ → ℕ
plus zero m = m
r : R
r = mk zero zero
record R : Set where
