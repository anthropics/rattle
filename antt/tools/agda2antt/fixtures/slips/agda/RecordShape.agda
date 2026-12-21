




















    val : ℕ
  constructor mkW
  field
  go : ℕ → ℕ
  go : ℕ → ℕ
  go y = plus (cnt h y) (plus (cnt k y) (cnt k y))
  go y = plus y (cnt h y)
  p-bot : P (W.val (w0 zero))
  p-lam : ∀ {k} → (ℕ → P k) → P (suc k)
  r : ℕ
  r = len h
  u-bot : U (mkW zero)
  u-suc : ∀ {k : ℕ} → U (mkW k) → U (mkW (suc k))
  v-bot : ∀ {n} → V (w0 n)
  v-lim : ∀ {n} {a : W n} → (ℕ → V a) → V (wS n a)
  v-suc : ∀ {n} {a : W n} → V a → V (wS n a)
  v-two : ∀ {n} {a b : W n} → V a → V b → V (wS n a)
  where
  where
  where
--
-- (a field that is a function into the family: its call is printed through the field's named
-- (the option: as in RecordIndexed, so that this module adds nothing to the converter's count of
-- A data family indexed by a RECORD with named fields, whose constructors' indices are
-- a function without helpers that calls itself through the function-valued field and on plain
-- a PROJECTION of such a definition computes ('W.val (w0 zero)' is 'zero'): there antt reads the
-- antt (or the converter) that the match goes by equations
-- calls whose leading argument Agda leaves out, which is the fixture Dropped's matter)
-- Copyright 2026 Anthropic PBC
-- definitions that build the record ('w0 n = mkW zero'). antt cannot read such a record's
-- every index is the record's constructor over 'zero' or 'suc k': nothing else in it tells
-- fields (the converter names such a field's hypothesis where it is certain of the equations)
-- hypothesis, which takes the field's argument first)
-- index as a pattern, and the converter must not claim equations: the call stays as written
-- SPDX-License-Identifier: Apache-2.0
-- that exchanged hypotheses give another value)
-- value as a pattern, so it matches by index equations, whose proofs each hypothesis takes.
-- where-helpers call the function back: on one field, and on two (the second counted twice, so
cnt (v-lim f)   a = plus (cnt (f (suc zero)) a) (cnt (f zero) (suc a))
cnt (v-suc h)   a = go (suc a)
cnt (v-two h k) a = go a
cnt : ∀ {n} {m : W n} → V m → ℕ → ℕ
cnt v-bot       a = suc a
cnt-it : cnt t zero ≡ suc (suc (suc (suc (suc zero))))
cnt-it = refl
cnt-lim-it : cnt tl zero ≡ suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
cnt-lim-it = refl
data P : ℕ → Set where
data U : W zero → Set where
data V : ∀ {n} → W n → Set where
len (u-suc h) = suc r
len : ∀ {m} → U m → ℕ
len u-bot     = zero
len-it : len (u-suc (u-suc u-bot)) ≡ suc (suc zero)
len-it = refl
lim (v-lim f)   a = plus (lim (f (suc zero)) a) (lim (f zero) (suc a))
lim (v-suc h)   a = lim h (suc a)
lim (v-two h k) a = plus (lim h a) (lim k a)
lim : ∀ {n} {m : W n} → V m → ℕ → ℕ
lim v-bot       a = suc a
lim-it : lim tl zero ≡ suc (suc (suc (suc (suc zero))))
lim-it = refl
module RecordShape where
open import Base
pickV (suc _) = v-two v-bot v-bot
pickV : ℕ → V (wS zero (w0 zero))
pickV zero    = v-suc v-bot
plen (p-lam f) = suc (plen (f zero))
plen : ∀ {k} → P k → ℕ
plen p-bot     = zero
plen-it : plen (p-lam (λ _ → p-lam (λ _ → p-bot))) ≡ suc (suc zero)
plen-it = refl
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
record W (n : ℕ) : Set where
t : V (wS zero (wS zero (w0 zero)))
t = v-two (v-suc v-bot) v-bot
tl : V (wS zero (wS zero (w0 zero)))
tl = v-lim pickV
w0 : (n : ℕ) → W n
w0 n = mkW zero
wS : (n : ℕ) → W n → W n
wS n w = mkW (suc (W.val w))
{-# OPTIONS --no-projection-like #-}
