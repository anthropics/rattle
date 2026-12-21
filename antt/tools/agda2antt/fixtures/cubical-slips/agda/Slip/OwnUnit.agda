-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.OwnUnit where

open import Cubical.Foundations.Prelude
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
import Cubical.Data.Unit.Base as U

-- This module's own Unit, with a level as antt's built-in one has and with two elements, and
-- its 'tt', beside Agda's unit type, for which the converter writes antt's 'Unit' and 'tt'.
data Unit {ℓ : Level} : Type ℓ where
  tt : Unit
  tt2 : Unit

