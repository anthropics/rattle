-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module HypArgs where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

data Q : ℕ → Set where
  q0 : (k : ℕ) → Q k

-- a leaf carries a number; the family is indexed, so that the functions below are printed by
-- clauses with a where block
data P (A : Set) : ℕ → Set where
  pl : ℕ → P A zero
  pn : {m : ℕ} → (ℕ → P A m) → P A (suc m)

-- Each function below has a where-helper that calls it back through the field of 'pn', and a
-- parameter of the matched type that depends on one of the function's arguments in a way the
-- converter can read off the dump for certain: antt's induction hypothesis fixes that argument,
-- so the emitted calls leave it out. The argument k, which nothing fixes, is varied by the body's
-- call, and a leaf's value weighs every argument differently.

-- a one-clause name that KEEPS its argument: 'D n' unfolds to 'Q n'
D : ℕ → Set
D n = Q n

de : (n : ℕ) → (k : ℕ) → {m : ℕ} → P (D n) m → ℕ → ℕ
de n k (pl v) a = plus (dbl v) (plus (dbl (dbl n)) (plus (dbl (dbl (dbl k))) a))
de n k (pn f) a = plus (de n (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = de n k (f i) (suc a)

-- de 1 1 (pn pl) 0 = de 1 2 (pl 1) 0 + de 1 1 (pl 2) 1 = (2 + 4 + 16 + 0) + (4 + 4 + 8 + 1) = 39
de-it : de (suc zero) (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (dbl (suc zero)))))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero))))
de-it = refl

-- a field of a variable, at a record WITH a parameter (reflection does not show the record's
-- parameters at the projection: the field's type is read at the variable's type)
record Bx (A : Set) : Set where
  constructor bx
  field
    unbox : A

fq : (r : Bx ℕ) → (k : ℕ) → {m : ℕ} → P (Q (Bx.unbox r)) m → ℕ → ℕ
fq r k (pl v) a = plus (dbl v) (plus (dbl (dbl (Bx.unbox r))) (plus (dbl (dbl (dbl k))) a))
fq r k (pn f) a = plus (fq r (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = fq r k (f i) (suc a)

fq-it : fq (bx (suc zero)) (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (dbl (suc zero)))))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero))))
fq-it = refl

-- a variable whose type is a NAME for a function type, applied
Op : Set
Op = ℕ → ℕ

fo : (g : Op) → (n : ℕ) → (k : ℕ) → {m : ℕ} → P (Q (g n)) m → ℕ → ℕ
fo g n k (pl v) a = plus (dbl v) (plus (dbl (dbl (g n))) (plus (dbl (dbl (dbl k))) a))
fo g n k (pn f) a = plus (fo g n (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = fo g n k (f i) (suc a)

fo-it : fo suc zero (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (dbl (suc zero)))))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero))))
fo-it = refl

-- a variable whose type is a universe's decoding, stuck on a variable code: a stuck type has no
-- η-law, so two variables of it differ
data Code : Set where
  cn : Code
  cb : Code

El : Code → Set
El cn = ℕ
El cb = Bool

data WE : (c : Code) → El c → Set where
  we : (c : Code) → (x : El c) → WE c x

fe : (c : Code) → (x : El c) → (k : ℕ) → {m : ℕ} → P (WE c x) m → ℕ → ℕ
fe c x k (pl v) a = plus (dbl v) (plus (dbl (dbl (dbl k))) a)
fe c x k (pn f) a = plus (fe c x (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = fe c x k (f i) (suc a)

-- fe cn 1 1 (pn pl) 0 = (2 + 16 + 0) + (4 + 8 + 1) = 31
