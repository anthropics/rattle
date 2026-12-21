-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Impostor.Use where

open import Cubical.Foundations.Prelude
import Cubical.Foundations.Equiv.Base as E
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Core.Glue
open import Cubical.Data.Nat.Base
import Impostor.Dep as D

-- Both faces are the library's identity equivalence: antt's V.
honest : ℕ ≡ ℕ
