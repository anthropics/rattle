-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- names for TextNames to import: each is spelled like a name the converter writes as text
module TextNamesDep where

open import Base

record R : Set where
  constructor mk
  field
    a : ℕ
    b : ℕ

-- like the binder of a record pattern
r : R
