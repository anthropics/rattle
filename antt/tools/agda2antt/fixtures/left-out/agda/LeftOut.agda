



























    .prf : val ≡ val
    .{h} : ℕ
    v : ℕ
    val : ℕ
  c : Set ℓ → D ℓ
  constructor sq
  d : D lzero → D ℓ
  e2 : (ℓ : Level) → E2
  e5 : {ℓ : Level} → ℕ → E5
  f0 : Set ℓ → UnderAFunction ℓ
  field
  field
  fn : (ℕ → UnderAFunction lzero) → UnderAFunction ℓ
  i0 : (.ℕ → Set) → DotInside
  ir : DotIndex zero
  m0 : A → SameLevels b A
  m1 : SameLevels b A → SameLevels b A
  oz : OnlyZero lzero
  p0 : DotParameter n
  p7  : Phantom (lsuc ℓ) A → Phantom ℓ A
  p70 : A → Phantom ℓ A
  p8 : WrittenOtherwise (ℓ ⊔ ℓ) → WrittenOtherwise ℓ
  r0 : SameLevels lzero ℕ → SameLevels ℓ ℕ → OfAnother ℓ
  s0 : Exchanged a b
  sw : Exchanged b a → Exchanged a b
  two : AfterAnIndex zero lzero
  w0 : .ℕ → W
-- A level as a constructor's argument. Left out: one value where Agda has one for each level.
-- A level as an index. Left out: a type with no index, of which 'oz' is an element at every level.
-- A level parameter that is not the same wherever the type occurs. Left out: 'd : D → D'.
-- a postulate is a hole in its body whatever its type; the mark is one in its signature
-- admits every type here, and 'allsame', 'f', 'second', 'hidden' and 'T': at another meaning, but
-- as a hypothesis: with the dot gone this says more than Agda's
-- Copyright 2026 Anthropic PBC
-- does not look for that: a hole all the same.
-- for the two types whose comments say otherwise.
-- in a definition's body
-- mark of irrelevance. Each declaration here that has such a thing must come out with a hole in
-- Nothing else of the type depends on the level, so here the meaning would be Agda's. The converter
-- SPDX-License-Identifier: Apache-2.0
-- that declaration; the ones marked "whole" have none. Printed with the thing left out, antt
-- the argument is printed, whatever it is
-- The dot. Left out: 'W' is ℕ, where in Agda all its elements are equal.
-- The same level, written otherwise: the meaning would be Agda's, and it is a hole all the same.
-- What antt has no way to say: universe levels anywhere but in front of a declaration, and the
-- whole
-- whole: ANOTHER declaration's type at another level has its level printed
-- whole: the levels are the same throughout, one of them hidden
allsame (e2 ℓ) = zero
allsame : E2 → ℕ
data AfterAnIndex : ℕ → Level → Set where
data D (ℓ : Level) : Set (lsuc ℓ) where
data DotIndex : .ℕ → Set where
data DotInside : Set₁ where
data DotParameter .(n : ℕ) : Set where
data E2 : Set where
data E5 : Set where
data Exchanged (a b : Level) : Set where
data OfAnother (ℓ : Level) : Set (lsuc ℓ) where
data OnlyZero : Level → Set where
data Phantom (ℓ : Level) (A : Set) : Set where
data SameLevels {a : Level} (b : Level) (A : Set a) : Set (a ⊔ b) where
data UnderAFunction (ℓ : Level) : Set (lsuc ℓ) where
data W : Set where
data WrittenOtherwise (ℓ : Level) : Set where
f : .ℕ → ℕ
f _ = zero
hidden : .{n : ℕ} → ℕ
hidden = zero
hyp : (.ℕ → ℕ) → ℕ
hyp h = h zero
hypAtAVariable : (.ℕ → ℕ) → ℕ → ℕ
hypAtAVariable h x = h x
module LeftOut where
open import Base
plain : ℕ → ℕ
plain n = n
postulate ax : .ℕ → ℕ
record HiddenField : Set where
record Sq : Set where
same : w0 zero ≡ w0 (suc zero)
same = refl
second : ℕ → .ℕ → ℕ
second n _ = n
T : Set
T = .ℕ → ℕ
