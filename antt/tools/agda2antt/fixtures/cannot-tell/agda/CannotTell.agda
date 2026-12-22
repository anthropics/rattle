
















  constructor tt
  g0 : (x : ⊤) → G x
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go : ℕ → ℕ
  go i = ae n (f i) (suc a)
  go i = ee n (f i) (suc a)
  go i = ke n (f i) (suc a)
  go i = pe n (f i) (suc a)
  go i = te k n (f i) (suc a)
  pl : ℕ → P A zero
  pn : {m : ℕ} → (ℕ → P A m) → P A (suc m)
  q0 : (k : ℕ) → Q k
  where
  where
  where
  where
  where
-- 'C n' spells n, and the one-clause name C computes it away, so by antt's rule its hypothesis
-- 'G (u n)' is stuck on n, and equal at every n all the same, because a record without fields
-- 'times k n' is stuck on k; whether what it is stuck in uses n the converter does not look into
-- argument short, and antt refused it
-- Copyright 2026 Anthropic PBC
-- has one value (η): by antt's rule its hypothesis takes n, and Agda lets the body's call vary it
-- its copy of C is a hole it holds C opaque and fixes n
-- pe with both calls keeping n: the landed converter wrote this one with a hypothesis one
-- SPDX-License-Identifier: Apache-2.0
-- takes n (and Agda lets the body's call vary it). But "computed away" is antt's to say: where
-- the matched argument's type under a name: which of its arguments stand in a parameter of P
-- the signature does not show
ae : (n : ℕ) → {m : ℕ} → PA n m → ℕ → ℕ
ae n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
ae n (pn f) a = plus (ae n (f (suc zero)) a) (go (suc (suc zero)))
C : ℕ → Set
C _ = ℕ
data G : ⊤ → Set where
data P (A : Set) : ℕ → Set where
data Q : ℕ → Set where
dbl : ℕ → ℕ
dbl n = plus n n
ee : (n : ℕ) → {m : ℕ} → P (G (u n)) m → ℕ → ℕ
ee n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
ee n (pn f) a = plus (ee (suc n) (f (suc zero)) a) (go (suc (suc zero)))
ke : (n : ℕ) → {m : ℕ} → P (C n) m → ℕ → ℕ
ke n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
ke n (pn f) a = plus (ke n (f (suc zero)) a) (go (suc (suc zero)))
module CannotTell where
open import Base
PA : ℕ → ℕ → Set
PA n m = P (Q n) m
pe : (n : ℕ) → {m : ℕ} → P (C n) m → ℕ → ℕ
pe n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
pe n (pn f) a = plus (pe (suc n) (f (suc zero)) a) (go (suc (suc zero)))
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
record ⊤ : Set where
te : (k n : ℕ) → {m : ℕ} → P (Q (times k n)) m → ℕ → ℕ
te k n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
te k n (pn f) a = plus (te k n (f (suc zero)) a) (go (suc (suc zero)))
times (suc m) k = plus k (times m k)
times : ℕ → ℕ → ℕ
times zero    k = zero
u (suc _) = tt
u : ℕ → ⊤
u zero    = tt
