











    ops : Ops A
    pick : {n : ℕ} → Vec A (suc n) → A
    size : ℕ
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  field
  field
  nil  : Vec A zero
  open Ops ops public
-- 'Str.pick r' is 'Ops.pick (Str.ops r)', short of n. antt's fields have no hidden binders, so
-- A function that is a chain of field projections short of the last field's hidden binder:
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- the converter writes n explicit in Ops and must pass it on in Str.pick's clause.
-- the fields of a field, opened publicly inside the record
data Vec (A : Set) : ℕ → Set where
head (cons x _) = x
head : {A : Set} {n : ℕ} → Vec A (suc n) → A
headOps : (A : Set) → Ops A
headOps A = record { pick = head ; size = zero }
module ProjChain where
none : ℕ
none = Str.size str
none-is : none ≡ zero
none-is = refl
one : ℕ
one = Str.pick str (cons (suc zero) nil)
one-is : one ≡ suc zero
one-is = refl
open import Base
record Ops (A : Set) : Set where
record Str (A : Set) : Set where
str : Str ℕ
str = record { ops = headOps ℕ }
