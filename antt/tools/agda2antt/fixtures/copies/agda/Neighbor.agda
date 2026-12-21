-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- An inner module with a parameter of the record's own type right before the record it opens:
-- types alone cannot tell which a copy's clause is about. Inner's own 'app' (a copy of R's) binds
-- both and calls R's at c, which tells src/dropped.rs that c is the record under Re and ReV.
module Neighbor where

open import Base

record Fn (A Z : Set) : Set where
  field app : (c : A) → Z

-- a record that opens its field's record publicly inside itself: R's module has an 'app' of its own
record R (A Z : Set) : Set where
  field
    fst0 : A
    inner : Fn A Z
  open Fn inner public

-- the neighbor y hidden
module D (B : Set) where
  module Inner {y : R (R B ℕ) (B → ℕ)} (c : R B ℕ) where
    open R c public

  -- the record alone: the copy under Re has as many binders left as R's app has, so nothing
  -- is left out of its clause
  module Alone (c : R B ℕ) where
    open R c public

module Re (n : ℕ) where
  open D ℕ public

