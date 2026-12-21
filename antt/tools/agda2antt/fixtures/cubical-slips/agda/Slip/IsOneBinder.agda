



-- '[ φ ] → A', in a signature and inside a type. Every other irrelevant binder is a hole
-- (fixtures/left-out).
-- A proof of IsOne is irrelevant in Agda and is never written in antt: '.(IsOne φ) → A' is
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
inASignature : (φ : I) → .(IsOne φ) → ℕ
inASignature φ o = zero
insideAType : (φ : I) → (.(IsOne φ) → ℕ) → ℕ
insideAType φ u = zero
module Slip.IsOneBinder where
open import Agda.Builtin.Nat using (zero) renaming (Nat to ℕ)
open import Cubical.Foundations.Prelude
{-# OPTIONS --cubical --guardedness #-}
