

















    @0 x : ℕ
    fst : A
    snd : B
    y : ℕ
  @0 gone : E
  all  : Fm (suc n) → Fm n
  atom : Fm n
  box : A → Box A
  constructor _,_
  constructor mk
  field
  field
  field z : ℕ
  ix : (n : ℕ) → Ix n
  kept : E
  p0 : ErasedParameter n
  w0 : (@0 n : ℕ) → W
-- a level has no binder in antt's text
-- Agda refuses 'x : E ; x = gone'
-- An erased record. The dump shows the mark on the record's constructor.
-- binder that each constructor gets for it has no mark but Agda's own
-- Copyright 2026 Anthropic PBC
-- hidden, and antt could infer it: it stays hidden in the text
-- parameters in a constructor's and a field's type for erased: that is no mark of the source's, and
-- SPDX-License-Identifier: Apache-2.0
-- the declarations marked "whole" must come out whole.
-- The mark of erasure, which antt does not have either. Under --erasure Agda itself takes the
-- whole
-- whole
-- whole
-- whole
-- whole
-- whole: the parameter varies, so it is printed as an index (fixtures/slips, VariedParameter), and the
data Box {ℓ : Level} (A : Set ℓ) : Set ℓ where
data E : Set where
data ErasedParameter (@0 n : ℕ) : Set where
data Fm (n : ℕ) : Set where
data Ix : ℕ → Set where
data W : Set where
e1 : unbox (box zero) ≡ zero
e1 = refl
erasedLevel : {@0 ℓ : Level} → Set ℓ → Set ℓ
erasedLevel A = A
f : (@0 n : ℕ) → ℕ
f _ = zero
hidden : {@0 n : ℕ} → Ix n → ℕ
hidden _ = zero
hyp : ((@0 n : ℕ) → ℕ) → ℕ
hyp h = h zero
module LeftOutErased where
open import Base
record @0 ErasedRecord : Set where
record Pair (A B : Set) : Set where
record R : Set where
swap : {A B : Set} → Pair A B → Pair B A
swap p = Pair.snd p , Pair.fst p
T : Set
T = (@0 n : ℕ) → ℕ
unbox (box a) = a
unbox : {ℓ : Level} {A : Set ℓ} → Box A → A
{-# OPTIONS --erasure #-}
