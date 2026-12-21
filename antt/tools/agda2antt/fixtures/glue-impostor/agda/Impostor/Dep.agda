


  idEquiv : (A : Type) → ℕ ≃ ℕ
-- Another module's definition that is merely CALLED idEquiv: some equivalence of ℕ with
-- Copyright 2026 Anthropic PBC
-- itself, which nothing says is the identity.
-- SPDX-License-Identifier: Apache-2.0
module Impostor.Dep where
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Prelude
postulate
{-# OPTIONS --cubical --guardedness #-}
