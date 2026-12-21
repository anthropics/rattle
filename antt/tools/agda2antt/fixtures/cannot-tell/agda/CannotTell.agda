-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module CannotTell where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

times : ℕ → ℕ → ℕ
times zero    k = zero
times (suc m) k = plus k (times m k)

record ⊤ : Set where
  constructor tt

u : ℕ → ⊤
u zero    = tt
u (suc _) = tt

data G : ⊤ → Set where
  g0 : (x : ⊤) → G x

data Q : ℕ → Set where
  q0 : (k : ℕ) → Q k

data P (A : Set) : ℕ → Set where
  pl : ℕ → P A zero
  pn : {m : ℕ} → (ℕ → P A m) → P A (suc m)

-- 'G (u n)' is stuck on n, and equal at every n all the same, because a record without fields
-- has one value (η): by antt's rule its hypothesis takes n, and Agda lets the body's call vary it
ee : (n : ℕ) → {m : ℕ} → P (G (u n)) m → ℕ → ℕ
ee n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
ee n (pn f) a = plus (ee (suc n) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = ee n (f i) (suc a)
