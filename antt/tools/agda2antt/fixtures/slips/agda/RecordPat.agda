-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Constructor patterns of a declared record (not the built-in Σ) with record patterns nested
-- inside them: antt's records have eta, so the whole pattern is one variable there and its
-- variables are read through projections.
module RecordPat where

open import Base

infixr 4 _,_

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
