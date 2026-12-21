-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What antt has no way to say: universe levels anywhere but in front of a declaration, and the
-- mark of irrelevance. Each declaration here that has such a thing must come out with a hole in
-- that declaration; the ones marked "whole" have none. Printed with the thing left out, antt
-- admits every type here, and 'allsame', 'f', 'second', 'hidden' and 'T': at another meaning, but
-- for the two types whose comments say otherwise.
module LeftOut where
open import Base

-- A level as an index. Left out: a type with no index, of which 'oz' is an element at every level.
data OnlyZero : Level → Set where
  oz : OnlyZero lzero

data AfterAnIndex : ℕ → Level → Set where
  two : AfterAnIndex zero lzero

-- A level as a constructor's argument. Left out: one value where Agda has one for each level.
data E2 : Set where
  e2 : (ℓ : Level) → E2

data E5 : Set where
  e5 : {ℓ : Level} → ℕ → E5

allsame : E2 → ℕ
allsame (e2 ℓ) = zero

-- A level parameter that is not the same wherever the type occurs. Left out: 'd : D → D'.
data D (ℓ : Level) : Set (lsuc ℓ) where
  c : Set ℓ → D ℓ
  d : D lzero → D ℓ

data Exchanged (a b : Level) : Set where
  s0 : Exchanged a b
  sw : Exchanged b a → Exchanged a b

-- Nothing else of the type depends on the level, so here the meaning would be Agda's. The converter
-- does not look for that: a hole all the same.
data Phantom (ℓ : Level) (A : Set) : Set where
  p70 : A → Phantom ℓ A
  p7  : Phantom (lsuc ℓ) A → Phantom ℓ A

-- The same level, written otherwise: the meaning would be Agda's, and it is a hole all the same.
data WrittenOtherwise (ℓ : Level) : Set where
  p8 : WrittenOtherwise (ℓ ⊔ ℓ) → WrittenOtherwise ℓ

data UnderAFunction (ℓ : Level) : Set (lsuc ℓ) where
  f0 : Set ℓ → UnderAFunction ℓ
  fn : (ℕ → UnderAFunction lzero) → UnderAFunction ℓ

-- whole: the levels are the same throughout, one of them hidden
data SameLevels {a : Level} (b : Level) (A : Set a) : Set (a ⊔ b) where
  m0 : A → SameLevels b A
  m1 : SameLevels b A → SameLevels b A

-- whole: ANOTHER declaration's type at another level has its level printed
