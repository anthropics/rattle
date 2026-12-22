




  (λ { (i = i0) → idEquiv ℕ ; (i = i1) → idEquiv ℕ })
  (λ { (i = i0) → ℕ ; (i = i1) → ℕ })
-- Copyright 2026 Anthropic PBC
-- reshapes an equivalence and when it reverses a path.
-- SPDX-License-Identifier: Apache-2.0
-- This module's own definition, spelled like the filler that the converter writes when it
module Slip.RevOwn where
open import Agda.Builtin.Cubical.Glue using (primGlue)
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Equiv.Base
open import Cubical.Foundations.Prelude
p : ℕ ≡ ℕ
p i = primGlue ℕ
q : ℕ ≡ ℕ
q i = p (~ i)
rev : ℕ → ℕ
rev n = n
{-# OPTIONS --cubical --guardedness #-}
