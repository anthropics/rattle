





-- Both faces are the library's identity equivalence: antt's V.
-- Copyright 2026 Anthropic PBC
-- projection applied to q and to x: not the second component of a literal pair.
-- SPDX-License-Identifier: Apache-2.0
-- The i = i1 face is the other module's idEquiv: not V's shape.
-- The i = i1 face's equivalence is a FUNCTION, the second component of q, applied to a pair
-- unglue over the impostor's Glue is not antt's vproj either.
-- whose own second component is the library's idEquiv. Agda hands 'q .snd x' over as the
applied : (q : Σ ℕ (λ _ → Σ Type (λ T → T ≃ T) → ℕ ≃ ℕ)) → ℕ ≡ ℕ
applied q i = Glue ℕ (λ { (i = i0) → (ℕ , E.idEquiv ℕ) ; (i = i1) → (ℕ , q .snd (ℕ , E.idEquiv ℕ)) })
honest : ℕ ≡ ℕ
honest i = Glue ℕ (λ { (i = i0) → (ℕ , E.idEquiv ℕ) ; (i = i1) → (ℕ , E.idEquiv ℕ) })
import Cubical.Foundations.Equiv.Base as E
import Impostor.Dep as D
impostor : ℕ ≡ ℕ
impostor i = Glue ℕ (λ { (i = i0) → (ℕ , E.idEquiv ℕ) ; (i = i1) → (ℕ , D.idEquiv ℕ) })
module Impostor.Use where
open import Cubical.Core.Glue
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Prelude
ungl : (i : I) → impostor i → ℕ
ungl i g = unglue (i ∨ ~ i) g
{-# OPTIONS --cubical --guardedness #-}
