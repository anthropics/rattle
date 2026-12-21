-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Two shapes that Agda accepts only WITH K and that antt's clause compiler refuses (it never
-- deletes 'a = a'): the uncurrying pass must leave both with-functions as Agda has them.
-- (src/uncurry.rs's unit test reads WithK.dump; README.md says how the dump is made. fixtures/slips
-- is --without-K, where Agda itself refuses these clauses.)
module WithK where

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′
