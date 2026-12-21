




  constructor box
  constructor cell
  constructor pack
  constructor tag
  field get : X
  field inner : Box A
  field item : A
  field lab : A
  open Box inner public
-- a record over a parameter whose type is the type parameter itself
-- a record that opens its field's own record publicly inside itself: Cell's module has a 'get'
-- Copyright 2026 Anthropic PBC
-- of its own, a copy of Box's, whose record argument Agda names r
-- Packed has before its record argument.
-- Records for InnerOpen: a box, and a record over the two parameters that InnerOpen's module
-- SPDX-License-Identifier: Apache-2.0
module Boxes where
record Box (X : Set) : Set where
record Cell (A : Set) (x : A) : Set where
record Pack (A : Set) (a : Box (Box A → A)) : Set where
record Tag (A : Set) (x : A) : Set where
