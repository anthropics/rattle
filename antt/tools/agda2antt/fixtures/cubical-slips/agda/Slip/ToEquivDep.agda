



-- By recursion: 'pf b' computes to 'idIsEquiv ℕ', and 'pf n' at a variable n is stuck.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
b : ℕ
b = suc (suc (suc zero))
module Slip.ToEquivDep where
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Equiv.Base
open import Cubical.Foundations.Function
open import Cubical.Foundations.Prelude
pf (suc n) = pf n
pf : ℕ → isEquiv (idfun ℕ)
pf zero = idIsEquiv ℕ
{-# OPTIONS --cubical --guardedness #-}
