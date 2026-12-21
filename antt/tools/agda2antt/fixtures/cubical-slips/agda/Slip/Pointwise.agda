-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.Pointwise where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base
open import Slip.PointwiseDep

five : ℕ → ℕ
five n = f.pointwise n

gg : ℕ → ℕ
gg zero = five zero
gg (suc n) = n

