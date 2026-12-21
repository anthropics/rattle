









    fst : A
    snd : A
  []  : List
  _∷_ : A → List → List
  cons : {n : ℕ} → A → B → Vec B n → Vec B (suc n)
  constructor mkPair
  field
  nil  : Vec B zero
-- A module with a parameter. Applying it makes Agda copy every data type, record, constructor
-- a parameter of its own beside the module's, and an index
-- and field declared here into the applying module (tools/agda2antt/README.md, "Module
-- applications").
-- Copyright 2026 Anthropic PBC
-- no constructors: a copy of it shows nothing of what it copies
-- SPDX-License-Identifier: Apache-2.0
-- uses the module's parameter only
data Empty : Set where
data List : Set where
data Vec (B : Set) : ℕ → Set where
first : Pair → A
first p = Pair.fst p
heads (cons a b v) = mkPair a a
heads : {n : ℕ} {B : Set} → Vec B (suc n) → Pair
length (x ∷ xs) = suc (length xs)
length : List → ℕ
length []       = zero
module Param (A : Set) where
open import Base
record Pair : Set where
swap (mkPair a b) = mkPair b a
swap : Pair → Pair
