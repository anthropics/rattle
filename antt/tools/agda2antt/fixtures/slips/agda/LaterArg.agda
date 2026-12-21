-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Functions over a type with an infinitary constructor whose recursive call, made through that
-- constructor's function-valued field, changes an argument AFTER the matched one. The converter
-- writes such a function as one 'elim', whose motive must then take the later arguments.
module LaterArg where

open import Base

data W : Set where
  leaf : W
  node : (ℕ → W) → W

-- the accumulator grows along the branch at zero
depth : W → ℕ → ℕ
depth leaf     acc = acc
depth (node f) acc = depth (f zero) (suc acc)

data Vec (A : Set) : ℕ → Set where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

-- two later arguments, one hidden, the other's type depending on it
path : W → {n : ℕ} → Vec ℕ n → ℕ
path leaf     {n} v = n
path (node f) {n} v = path (f n) (cons n v)

