-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Copies whose record argument is hidden or an instance argument, after a neighbor of the record's
-- own type. In HH, VH and II the λ of the stored clause has the visibility of the next binder, so
-- nothing in the clause shows that a parameter is left out.
module HiddenRecord where

open import Base

record Box (X : Set) : Set where
  constructor box
  field get : X

module D (B : Set) where
  module HH {a : Box (Box B → B)} {b : Box B} where
    open Box b public
  module VH (a : Box (Box B → B)) {b : Box B} where
    open Box b public
  module II ⦃ a : Box (Box B → B) ⦄ ⦃ b : Box B ⦄ where
    open Box b public
  module HI {a : Box (Box B → B)} ⦃ b : Box B ⦄ where
    open Box b public
  module Inst (a : Box (Box B → B)) where
    open Box ⦃ ... ⦄ public

module Re (n : ℕ) where
  open D ℕ public

one two : ℕ
