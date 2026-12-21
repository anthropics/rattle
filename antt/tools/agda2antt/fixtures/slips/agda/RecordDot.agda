-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A variable of a record type that a LATER match in the same clause refines. Agda stores it as
-- the record's constructor pattern, a bound variable and a dot: 'ctx {o = (g , .z)} (step {.g} d)'.
-- antt has no such patterns: the converter writes the one variable o and reads g as o's field.
module RecordDot where

open import Base

record Pair (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

record Sig : Set₁ where
  field
    Con : Set
    Tm  : Con → Set
    z   : {g : Con} → Tm g

data Tag : Set where
  one two : Tag

