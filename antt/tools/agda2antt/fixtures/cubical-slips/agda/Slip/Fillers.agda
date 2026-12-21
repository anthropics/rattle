












    flip : (i : I) → rev (~ i) ≡ rev (~ i)
    rev : x ≡ y
  field
-- A field spelled like a filler, and a later field whose type applies it at '~ i'.
-- A hidden argument spelled like a filler that stays hidden, since the next argument's type
-- A hidden argument spelled like a filler, which no later argument determines: the converter
-- and of their type.
-- conn∧ p i1 i0 = p (i1 ∧ i0) = p i0 = x, and conn∨ p i0 i1 = p (i0 ∨ i1) = p i1 = y.
-- Copyright 2026 Anthropic PBC
-- determines it. Its name is a label, which cannot be changed, and the signature applies a
-- lab p i0 = p (~ i0) = p i1 = y.
-- makes it explicit and primes it.
-- module's filler of that name.
-- path at '~ i'.
-- SPDX-License-Identifier: Apache-2.0
-- The outer 'meet' is the definition above. For 'p (i ∧ j)' the converter writes the support
-- This module's own definitions, spelled like two of the support module's interval fillers
conn∧ : {A : Type} {x y : A} (p : x ≡ y) → (i j : I) → A
conn∧ {A = A} p i j = meet {A = A} (λ k → p (i ∧ j)) i j
conn∨ : {A : Type} {x y : A} (p : x ≡ y) → (i j : I) → A
conn∨ {A = A} p i j = join {A = A} (λ k → p (i ∨ j)) i j
join : {A : Type} → (I → A) → I → I → A
join p i j = p i
lab : {A : Type} {x y : A} {rev : A} (p : x ≡ y) → I → A
lab p i = p (~ i)
lab-sig : {A : Type} {rev : A} (p : rev ≡ rev) (i : I) → p (~ i) ≡ p (~ i)
lab-sig p i = refl
meet : {A : Type} → (I → A) → I → I → A
meet p i j = p i
mkSym : {A : Type} {x y : A} (p : x ≡ y) → Sym x y
mkSym p = record { rev = p ; flip = λ i → refl }
module Slip.Fillers where
open import Cubical.Foundations.Prelude
record Sym {A : Type} (x y : A) : Type where
test~ : {A : Type} {x y : A} (p : x ≡ y) → lab {rev = x} p i0 ≡ y
test~ p = refl
test∧ : {A : Type} {x y : A} (p : x ≡ y) → conn∧ p i1 i0 ≡ x
test∧ p = refl
test∨ : {A : Type} {x y : A} (p : x ≡ y) → conn∨ p i0 i1 ≡ y
test∨ p = refl
{-# OPTIONS --cubical --guardedness #-}
