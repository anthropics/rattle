







-- A path between functions given by clauses on the function's argument: the converter makes a
-- A use of the import that is emitted after the helper's declaration.
-- Copyright 2026 Anthropic PBC
-- private definition that takes the argument before the dimension, for which 'f-pointwise' is
-- SPDX-License-Identifier: Apache-2.0
-- the first name it would take; the imported 'f.pointwise' is spelled so.
f : gg ≡ gg
f i (suc n) = n
f i zero = five zero
five : ℕ → ℕ
five n = f.pointwise n
gg (suc n) = n
gg : ℕ → ℕ
gg zero = five zero
module Slip.Pointwise where
open import Cubical.Data.Nat.Base
open import Cubical.Foundations.Prelude
open import Slip.PointwiseDep
test-f : f i0 zero ≡ suc (suc (suc (suc (suc zero))))
test-f = refl
test-use : use ≡ suc (suc (suc (suc (suc zero))))
test-use = refl
use : ℕ
use = f.pointwise zero
{-# OPTIONS --cubical --guardedness #-}
