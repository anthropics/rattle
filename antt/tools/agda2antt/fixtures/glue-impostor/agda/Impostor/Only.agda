


-- Copyright 2026 Anthropic PBC
-- exactly as the library's would be.
-- SPDX-License-Identifier: Apache-2.0
-- This module imports the other module's idEquiv alone, so it is printed bare, 'idEquiv',
alone : ℕ ≡ ℕ
alone i = Glue ℕ (λ { (i = i0) → (ℕ , idEquiv ℕ) ; (i = i1) → (ℕ , idEquiv ℕ) })
module Impostor.Only where
open import Cubical.Core.Glue
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Prelude
open import Impostor.Dep
{-# OPTIONS --cubical --guardedness #-}
