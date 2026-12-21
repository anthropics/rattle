





















  A : Type ℓ
  ℓ : Level
-- a dead face beside a face on a variable
-- a partial element as an argument
-- A system written as a function of its dimension and used at an end: Agda's term keeps the face
-- Copyright 2026 Anthropic PBC
-- cubical subtypes
-- one face, dead at i1: no face is left
-- SPDX-License-Identifier: Apache-2.0
-- that cannot hold there, 'i1 = i0'. antt refuses text under such a face, so the converter leaves
-- the face out. The equations tell which face was kept.
-- the same under a λ
arg0 : {a b : A} (p : a ≡ b) → A
arg0 {a = a} p = take (~ i1) (sys1 p i1 i1) a
arg1 : {a b c : A} (p : a ≡ b) (q : a ≡ c) → A
arg1 {a = a} p q = take (i1 ∨ ~ i1) (sys p q i1 i1) a
at0 : {a b c : A} (p : a ≡ b) (q : a ≡ c) → A
at0 {a = a} p q = hcomp (sys p q i0) a
at0-is : {a b c : A} (p : a ≡ b) (q : a ≡ c) → at0 p q ≡ b
at0-is p q = refl
at1 : {a b c : A} (p : a ≡ b) (q : a ≡ c) → A
at1 {a = a} p q = hcomp (sys p q i1) a
at1-is : {a b c : A} (p : a ≡ b) (q : a ≡ c) → at1 p q ≡ c
at1-is p q = refl
at1λ : {a b c : A} (p : a ≡ b) (q : a ≡ c) → A
at1λ {a = a} p q = hcomp (λ k → sys p q i1 k) a
at1λ-is : {a b c : A} (p : a ≡ b) (q : a ≡ c) → at1λ p q ≡ c
at1λ-is p q = refl
live1 : {a b : A} (p : a ≡ b) → A
live1 {a = a} p = hcomp (sys1 p i0) a
live1-is : {a b : A} (p : a ≡ b) → live1 p ≡ b
live1-is p = refl
mixed : {a b c : A} (p : a ≡ b) (q : a ≡ c) → I → A
mixed {a = a} p q i = hcomp (sys2 p q i i1) a
module Slip.DeadFaces where
none : {a b : A} (p : a ≡ b) → A
none {a = a} p = hcomp (sys1 p i1) a
open import Cubical.Foundations.Prelude
private variable
sub0 : {a b : A} (p : a ≡ b) → A [ ~ i1 ↦ sys1 p i1 i1 ]
sub0 {a = a} p = inS a
sub1 : {a b c : A} (p : a ≡ b) (q : a ≡ c) → A [ i1 ∨ ~ i1 ↦ sys p q i1 i1 ]
sub1 {c = c} p q = inS c
sys : {a b c : A} (p : a ≡ b) (q : a ≡ c) (i k : I) → Partial (i ∨ ~ i) A
sys p q i k (i = i0) = p k
sys p q i k (i = i1) = q k
sys1 : {a b : A} (p : a ≡ b) (i k : I) → Partial (~ i) A
sys1 p i k (i = i0) = p k
sys2 : {a b c : A} (p : a ≡ b) (q : a ≡ c) (i j k : I) → Partial (~ i ∨ ~ j) A
sys2 {a = a} p q i j k (i = i0) = a
sys2 {a = a} p q i j k (j = i0) = a
take : (φ : I) → Partial φ A → A → A
take φ u x = x
{-# OPTIONS --cubical --guardedness #-}
