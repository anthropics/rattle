


  (λ { (i = i0) → (idfun ℕ , pf b) ; (i = i1) → idEquiv ℕ })
  (λ { (i = i0) → ℕ ; (i = i1) → ℕ })
-- Copyright 2026 Anthropic PBC
-- form of an equivalence, which binds the point of the codomain, and calls that binder 'b'.
-- SPDX-License-Identifier: Apache-2.0
-- The equivalence at i = i0 mentions the imported 'b'. The converter reshapes it into antt's
module Slip.ToEquiv where
open import Agda.Builtin.Cubical.Glue using (primGlue)
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Equiv.Base
open import Cubical.Foundations.Function
open import Cubical.Foundations.Prelude
open import Slip.ToEquivDep
p : ℕ ≡ ℕ
p i = primGlue ℕ
{-# OPTIONS --cubical --guardedness #-}
