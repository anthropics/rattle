






  nil : (a : A) → Path A a a
-- 'pp' is the cubical path type.
-- Copyright 2026 Anthropic PBC
-- of its arguments: the converter writes the support module's 'Path' by name.
-- SPDX-License-Identifier: Apache-2.0
-- This module's own Path, an inductive family, beside the library's, which is reached short
data Path {ℓ} (A : Type ℓ) : A → A → Type ℓ where
import Cubical.Core.Primitives as P
loop : pp ℕ zero zero
loop = λ _ → zero
module Slip.OwnPath where
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Prelude hiding (Path)
own : Path ℕ zero zero
own = nil zero
pp : (A : Type) → A → A → Type
pp = P.Path
test-pp : pp ℕ zero zero ≡ (zero ≡ zero)
test-pp = refl
{-# OPTIONS --cubical --guardedness #-}
