-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A function that is a chain of field projections short of the last field's hidden binder:
-- 'Str.pick r' is 'Ops.pick (Str.ops r)', short of n. antt's fields have no hidden binders, so
-- the converter writes n explicit in Ops and must pass it on in Str.pick's clause.
module ProjChain where

open import Base

data Vec (A : Set) : ℕ → Set where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

record Ops (A : Set) : Set where
  field
    pick : {n : ℕ} → Vec A (suc n) → A
    size : ℕ

-- the fields of a field, opened publicly inside the record
record Str (A : Set) : Set where
  field
    ops : Ops A
