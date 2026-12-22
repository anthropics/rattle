








    l : A
    o1 : A
    o2 : B
    r : B
  constructor both
  field
  field
  inl : A → Either
  inr : B → Either
  tag : (a : A) → B → Tag a
-- Copyright 2026 Anthropic PBC
-- opened publicly: a module that applies this one sees o1 and o2 as second names of the fields
-- SPDX-License-Identifier: Apache-2.0
data Either : Set where
data Tag : A → Set where
fromL (inl a) b = b
fromL (inr b') b = b'
fromL : Either → B → B
module Param2 (A B : Set) where
open import Base
open Opened public
record Both : Set where
record Opened : Set where
untag (tag a b) = b
untag : {a : A} → Tag a → B
