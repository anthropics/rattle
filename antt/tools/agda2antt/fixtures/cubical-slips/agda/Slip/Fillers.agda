-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.Fillers where

open import Cubical.Foundations.Prelude

-- This module's own definitions, spelled like two of the support module's interval fillers
-- and of their type.
meet : {A : Type} → (I → A) → I → I → A
meet p i j = p i

join : {A : Type} → (I → A) → I → I → A
join p i j = p i

-- The outer 'meet' is the definition above. For 'p (i ∧ j)' the converter writes the support
-- module's filler of that name.
conn∧ : {A : Type} {x y : A} (p : x ≡ y) → (i j : I) → A
conn∧ {A = A} p i j = meet {A = A} (λ k → p (i ∧ j)) i j

conn∨ : {A : Type} {x y : A} (p : x ≡ y) → (i j : I) → A
conn∨ {A = A} p i j = join {A = A} (λ k → p (i ∨ j)) i j

-- conn∧ p i1 i0 = p (i1 ∧ i0) = p i0 = x, and conn∨ p i0 i1 = p (i0 ∨ i1) = p i1 = y.
test∧ : {A : Type} {x y : A} (p : x ≡ y) → conn∧ p i1 i0 ≡ x
test∧ p = refl
