













  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  leaf : W
  nil  : Vec A zero
  node : (ℕ → W) → W
  tag : Tag w
-- a later argument whose TYPE depends on the matched variable
-- constructor's function-valued field, changes an argument AFTER the matched one. The converter
-- Copyright 2026 Anthropic PBC
-- Functions over a type with an infinitary constructor whose recursive call, made through that
-- SPDX-License-Identifier: Apache-2.0
-- the accumulator grows along the branch at zero
-- the later argument stays the clause's own: the motive stays as it was
-- two later arguments, one hidden, the other's type depending on it
-- writes such a function as one 'elim', whose motive must then take the later arguments.
data Tag (w : W) : Set where
data Vec (A : Set) : ℕ → Set where
data W : Set where
depth (node f) acc = depth (f zero) (suc acc)
depth : W → ℕ → ℕ
depth leaf     acc = acc
depth-is : depth two zero ≡ suc (suc zero)
depth-is = refl
module LaterArg where
open import Base
path (node f) {n} v = path (f n) (cons n v)
path : W → {n : ℕ} → Vec ℕ n → ℕ
path leaf     {n} v = n
path-is : path two nil ≡ suc (suc zero)
path-is = refl
same (node f) acc = suc (same (f acc) acc)
same : W → ℕ → ℕ
same leaf     acc = acc
same-is : same two zero ≡ suc (suc zero)
same-is = refl
two : W
two = node (λ _ → node (λ _ → leaf))
walk (node f) t n = walk (f zero) tag (suc n)
walk : (w : W) → Tag w → ℕ → ℕ
walk leaf     t n = n
walk-is : walk two tag zero ≡ suc (suc zero)
walk-is = refl
