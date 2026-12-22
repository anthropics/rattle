


-- Copyright 2026 Anthropic PBC
-- Cubical/Foundations/Equiv/Base.agda.
-- letter, and is another definition: of the file Cubical.agda, not of the library's
-- SPDX-License-Identifier: Apache-2.0
-- The i = i1 face's equivalence has the library's qualified name as its own, letter for
import Cubical as C
import Cubical.Foundations.Equiv.Base as E
module Impostor.Spoof where
open import Cubical.Core.Glue
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Prelude
spoof : ℕ ≡ ℕ
spoof i = Glue ℕ (λ { (i = i0) → (ℕ , E.idEquiv ℕ) ; (i = i1) → (ℕ , C.Foundations.Equiv.Base.idEquiv ℕ) })
{-# OPTIONS --cubical --guardedness #-}
