




    fst : A
    snd : P fst
  constructor _,_
  field
  leaf : Tree
  node : (a : A) → P a → Tree → Tree
  pt : Pointed a₀ a₀
-- A parameter the declarations depend on: a record whose second field's type mentions the
-- Copyright 2026 Anthropic PBC
-- first, a data type with such a field, and an indexed family with a parameter of its own.
-- SPDX-License-Identifier: Apache-2.0
data Pointed (a₀ : A) : A → Set where
data Tree : Set where
getFst : Sig → A
getFst s = Sig.fst s
module DepParam (A : Set) (P : A → Set) where
record Sig : Set where
