-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A module with a parameter. Applying it makes Agda copy every data type, record, constructor
-- and field declared here into the applying module (tools/agda2antt/README.md, "Module
-- applications").
module Param (A : Set) where

open import Base

-- uses the module's parameter only
data List : Set where
  []  : List
  _∷_ : A → List → List

-- a parameter of its own beside the module's, and an index
data Vec (B : Set) : ℕ → Set where
  nil  : Vec B zero
  cons : {n : ℕ} → A → B → Vec B n → Vec B (suc n)

record Pair : Set where
