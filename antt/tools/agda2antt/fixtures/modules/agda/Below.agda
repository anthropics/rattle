-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Named modules that the file needs, and that need the file.
module Below where

open import Base

data Coin : Set where
  penny pound : Coin

unit : ℕ
unit = one

Purse : ℕ
Purse = three

module Purse where
  worth : Coin → ℕ
  worth penny = unit
  worth pound = plus unit two

  P : ℕ
  P = worth pound

  under : let Q = P in {P : ℕ} → P ≡ Q → ℕ
  under {P} _ = suc P

record Pair : Set where
