-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module Pre where
open import Base public

data L : Set where
  nil : L
  cons : ℕ → L → L

app : L → L → L
app nil ys = ys
app (cons x xs) ys = cons x (app xs ys)

plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

data T : Set where
  lf : ℕ → T
  node : T → T → T

data Maybe′ : Set where
  none : Maybe′
  some : ℕ → Maybe′

pred? : ℕ → Maybe′
pred? zero = none
pred? (suc n) = some n

even? : ℕ → Bool
even? zero = true
even? (suc zero) = false
