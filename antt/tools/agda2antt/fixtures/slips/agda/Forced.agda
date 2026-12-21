












  fsuc  : {n : ℕ} → Fin n → Fin (suc n)
  fzero : {n : ℕ} → Fin (suc n)
  some : {n : ℕ} → Fin n → SomeFin
  tag : (a : ℕ) → Bool → Tag a
-- (its default) Agda moves such a match onto the index and dots the constructor's argument; the
-- a constructor pattern at a HIDDEN field that the index determines
-- converter runs Agda with --no-forcing, under which the match stays where it was written.
-- Copyright 2026 Anthropic PBC
-- Matches on arguments that a data type's indices determine. With Agda's forcing analysis on
-- SPDX-License-Identifier: Apache-2.0
-- the right-hand side names what that pattern bound
-- the same at a VISIBLE field
-- the same inside the cases of a pattern-matching λ
data Fin : ℕ → Set where
data SomeFin : Set where
data Tag : ℕ → Set where
isZ (fsuc i)        = zero
isZ (fzero {suc m}) = suc zero
isZ (fzero {zero})  = zero
isZ : {n : ℕ} → Fin n → ℕ
isZ-it : isZ (fzero {suc zero}) ≡ suc zero
isZ-it = refl
module Forced where
open import Base
pred? (fsuc i)        = zero
pred? (fzero {suc m}) = m
pred? (fzero {zero})  = zero
pred? : {n : ℕ} → Fin n → ℕ
pred?-it : pred? (fzero {suc (suc zero)}) ≡ suc zero
pred?-it = refl
untag (tag a b) = a
untag : {a : ℕ} → Tag a → ℕ
untag-it : untag (tag (suc zero) true) ≡ suc zero
untag-it = refl
which : SomeFin → ℕ
which = λ { (some (fzero {zero})) → zero ; (some (fzero {suc m})) → suc m ; (some (fsuc i)) → zero }
which-it : which (some (fzero {suc zero})) ≡ suc zero
which-it = refl
