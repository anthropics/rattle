-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.DeadFaces where

open import Cubical.Foundations.Prelude

-- A system written as a function of its dimension and used at an end: Agda's term keeps the face
-- that cannot hold there, 'i1 = i0'. antt refuses text under such a face, so the converter leaves
-- the face out. The equations tell which face was kept.

private variable
  ℓ : Level
  A : Type ℓ

sys : {a b c : A} (p : a ≡ b) (q : a ≡ c) (i k : I) → Partial (i ∨ ~ i) A
sys p q i k (i = i0) = p k
sys p q i k (i = i1) = q k

at1 : {a b c : A} (p : a ≡ b) (q : a ≡ c) → A
at1 {a = a} p q = hcomp (sys p q i1) a

at1-is : {a b c : A} (p : a ≡ b) (q : a ≡ c) → at1 p q ≡ c
at1-is p q = refl

at0 : {a b c : A} (p : a ≡ b) (q : a ≡ c) → A
at0 {a = a} p q = hcomp (sys p q i0) a

at0-is : {a b c : A} (p : a ≡ b) (q : a ≡ c) → at0 p q ≡ b
at0-is p q = refl

-- the same under a λ
at1λ : {a b c : A} (p : a ≡ b) (q : a ≡ c) → A
at1λ {a = a} p q = hcomp (λ k → sys p q i1 k) a

at1λ-is : {a b c : A} (p : a ≡ b) (q : a ≡ c) → at1λ p q ≡ c
at1λ-is p q = refl
