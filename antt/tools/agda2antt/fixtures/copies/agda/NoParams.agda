-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Copies of the field of a record WITHOUT parameters, out of inner modules still to be applied: the
-- call in what Agda elaborates a copy's name to has no argument left out. In Lab the neighbor is
-- another record with a field of the same label, so the clause as Agda stores it type-checks in
-- antt too, with the neighbor's value.
module NoParams where

open import Base

record Box0 : Set where
  constructor box0
  field get0 : ℕ

record Y0 : Set where
  constructor mkY0
  field get0 : Box0 → ℕ

module D (B : Set) where
  module Inner (a : ℕ) (b : Box0) where
    open Box0 b public
  module Two (y : Box0) (c : Box0) where
    open Box0 c public
  module Lab (y : Y0) (c : Box0) where
    open Box0 c public
  module Hid (y : Box0) {c : Box0} where
    open Box0 c public
  module Alone (c : Box0) where
    open Box0 c public

module Re (n : ℕ) where
  open D ℕ public

