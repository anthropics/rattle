-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A parameter the declarations depend on: a record whose second field's type mentions the
-- first, a data type with such a field, and an indexed family with a parameter of its own.
module DepParam (A : Set) (P : A → Set) where

record Sig : Set where
  constructor _,_
  field
    fst : A
