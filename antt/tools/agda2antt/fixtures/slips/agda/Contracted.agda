-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A lemma whose own signature keeps its binders hidden, given where a type asks for the same
-- hidden binders nested inside it: Agda stores the value eta-contracted (the bare lemma). The
-- converter prints every hidden binder that is not in a declaration's own signature as an
-- explicit one, so it must expand the value into a λ again.
module Contracted where

open import Base

lemma : {n : ℕ} → n ≡ n
lemma = refl

record Stmt : Set where
  field
    every : {n : ℕ} → n ≡ n

-- as a record literal and as a copattern definition
byLiteral : Stmt
byLiteral = record { every = lemma }

byCopattern : Stmt
Stmt.every byCopattern = lemma

-- as a function's argument
use : ({n : ℕ} → n ≡ n) → zero ≡ zero
use f = f

used : zero ≡ zero
used = use lemma

-- a lemma with a visible argument first, partly applied
lemma₂ : (m : ℕ) {n : ℕ} → n ≡ n
lemma₂ m = refl

partly : Stmt
partly = record { every = lemma₂ zero }

-- the same through a pair type whose second component's type is a family applied: the hidden
-- binders show only once the family is given
record DPair (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

Stmt₂ : Set
Stmt₂ = DPair ℕ (λ _ → {n : ℕ} → n ≡ n)

pair : Stmt₂
pair = zero , lemma

nested : DPair ℕ (λ _ → DPair ℕ (λ _ → {n : ℕ} → n ≡ n))
nested = zero , (zero , lemma₂ zero)

-- and what such a statement is for: its proof, used at a number
at-one : suc zero ≡ suc zero
at-one = DPair.snd pair {suc zero}

-- two hidden binders, whose order shows in the type
data Pair2 : ℕ → ℕ → Set where
  mk2 : (a b : ℕ) → Pair2 a b

two : {a b : ℕ} → Pair2 a b
two {a} {b} = mk2 a b

useTwo : ({a b : ℕ} → Pair2 a b) → Pair2 zero (suc zero)
useTwo f = f

usedTwo : Pair2 zero (suc zero)
usedTwo = useTwo two

