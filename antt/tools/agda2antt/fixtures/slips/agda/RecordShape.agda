-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --no-projection-like #-}
-- (the option: as in RecordIndexed, so that this module adds nothing to the converter's count of
-- calls whose leading argument Agda leaves out, which is the fixture Dropped's matter)
--
-- A data family indexed by a RECORD with named fields, whose constructors' indices are
-- definitions that build the record ('w0 n = mkW zero'). antt cannot read such a record's
-- value as a pattern, so it matches by index equations, whose proofs each hypothesis takes.
module RecordShape where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

record W (n : ℕ) : Set where
  constructor mkW
  field
    val : ℕ

w0 : (n : ℕ) → W n
w0 n = mkW zero

wS : (n : ℕ) → W n → W n
wS n w = mkW (suc (W.val w))

data V : ∀ {n} → W n → Set where
  v-bot : ∀ {n} → V (w0 n)
  v-suc : ∀ {n} {a : W n} → V a → V (wS n a)
  v-two : ∀ {n} {a b : W n} → V a → V b → V (wS n a)
  v-lim : ∀ {n} {a : W n} → (ℕ → V a) → V (wS n a)

-- where-helpers call the function back: on one field, and on two (the second counted twice, so
-- that exchanged hypotheses give another value)
cnt : ∀ {n} {m : W n} → V m → ℕ → ℕ
cnt v-bot       a = suc a
cnt (v-suc h)   a = go (suc a)
  where
  go : ℕ → ℕ
  go y = plus y (cnt h y)
cnt (v-two h k) a = go a
  where
  go : ℕ → ℕ
  go y = plus (cnt h y) (plus (cnt k y) (cnt k y))
-- (a field that is a function into the family: its call is printed through the field's named
-- hypothesis, which takes the field's argument first)
cnt (v-lim f)   a = plus (cnt (f (suc zero)) a) (cnt (f zero) (suc a))

t : V (wS zero (wS zero (w0 zero)))
t = v-two (v-suc v-bot) v-bot
