-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Records for InnerOpen: a box, and a record over the two parameters that InnerOpen's module
-- Packed has before its record argument.
module Boxes where

record Box (X : Set) : Set where
  constructor box
  field get : X

record Pack (A : Set) (a : Box (Box A → A)) : Set where
  constructor pack
