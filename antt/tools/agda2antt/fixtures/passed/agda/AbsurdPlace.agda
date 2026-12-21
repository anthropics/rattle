-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module AbsurdPlace where
open import Pre

-- A helper's call of its parent has a variable that the helper binds itself at a place that the
-- parent matches on ONLY by an absurd pattern. The recursion goes down on another argument.

data Or (A B : Set) : Set where
  inl : A → Or A B
  inr : B → Or A B

data Lt : ℕ → ℕ → Set where
  lz : {m : ℕ} → Lt zero (suc m)
  ls : {k m : ℕ} → Lt k m → Lt (suc k) (suc m)

or : Bool → Bool → Bool
or true b = true
or false b = b

or-true : (a b : Bool) → or a b ≡ true → Or (a ≡ true) (b ≡ true)
or-true true b e = inl refl
or-true false b e = inr e

anyB : ℕ → (ℕ → Bool) → Bool
anyB zero p = false
anyB (suc m) p = or (anyB m p) (p m)

cong-suc : {k m : ℕ} → k ≡ m → suc k ≡ suc m
cong-suc refl = refl

split : (k m : ℕ) → Lt k (suc m) → Or (Lt k m) (k ≡ m)
split zero zero lz = inr refl
split zero (suc m) lz = inl lz
split (suc k) zero (ls ())
split (suc k) (suc m) (ls l) = step (split k m l)
  where
  step : Or (Lt k m) (k ≡ m) → Or (Lt (suc k) (suc m)) (suc k ≡ suc m)
