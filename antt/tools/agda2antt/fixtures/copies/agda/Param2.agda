-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module Param2 (A B : Set) where

open import Base

data Either : Set where
  inl : A → Either
  inr : B → Either

record Both : Set where
  constructor both
  field
    l : A
    r : B

