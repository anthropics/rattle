-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Recursion through a field that is a FUNCTION into the matched type ('size (lam h) = suc (size
-- (h zero))') where antt makes the match by index equations (here because a constructor's own
-- index is a stuck term, 'plus m n'). antt admits the written call, and the converter writes it.
module InfiniteHyp where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

data D : ℕ → ℕ → Set where
  leaf : {e : ℕ} → D e zero
  app  : {e m n : ℕ} → D e m → D e n → D e (plus m n)
  lam  : {e m : ℕ} → ((x : ℕ) → D (suc e) m) → D e (suc m)
  two  : {e m : ℕ} → ((x y : ℕ) → D e m) → D e m
  mix  : {e m : ℕ} → D e m → ((x : ℕ) → D e m) → D e (suc m)

size : {e m : ℕ} → D e m → ℕ
size leaf      = zero
size (app f a) = suc (plus (size f) (size a))
size (lam h)   = suc (size (h zero))
size (two h)   = suc (size (h zero (suc zero)))
-- (a direct field beside the function field: the call on it stays as written)
size (mix f h) = plus (size f) (size (h zero))

t : D zero (suc zero)
t = lam (λ x → two (λ y z → leaf))

size-it : size t ≡ suc (suc zero)
size-it = refl

u : D zero (suc (suc zero))
u = mix t (λ x → t)

size-mix : size u ≡ suc (suc (suc (suc zero)))
size-mix = refl

-- An indexed family whose constructors' own indices are all variables or constructors of
-- variables: antt makes the match without index equations and resolves the call through the
-- function field itself, so the clauses are printed as Agda has them (the one-'elim' form,
-- whose motive binds no index, is for unindexed types only: 'sz' below keeps it)
data Tr : ℕ → Set where
  tl : Tr zero
  tn : {m : ℕ} → (ℕ → Tr m) → Tr (suc m)

tsize : {m : ℕ} → Tr m → ℕ
tsize tl     = zero
tsize (tn h) = suc (tsize (h zero))

tsize-it : tsize (tn (λ _ → tl)) ≡ suc zero
tsize-it = refl

data W : Set where
  wl : W
