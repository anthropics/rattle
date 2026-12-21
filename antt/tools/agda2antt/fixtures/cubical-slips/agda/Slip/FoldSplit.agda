-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.FoldSplit where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base

both : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
both f g n = f n + g n

