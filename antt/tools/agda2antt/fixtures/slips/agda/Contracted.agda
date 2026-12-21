







































      rf : {n : ℕ} → X → n ≡ n
    all : AllRefl
    every : {n : ℕ} → n ≡ n
    field
    fst : A
    inst : {{n : ℕ}} → n ≡ n
    later : ℕ → {n : ℕ} → n ≡ n
    snd : B fst
  box : ({n : ℕ} → n ≡ n) → Box
  constructor _,_
  field
  field
  field
  field
  field
  inM : R
  inM = record { rf = lemX }
  lemX : {n : ℕ} → X → n ≡ n
  lemX x = refl
  mk2 : (a b : ℕ) → Pair2 a b
  record R : Set where
-- a data constructor's field, with the data type stated and as a function's argument
-- A lemma whose own signature keeps its binders hidden, given where a type asks for the same
-- a lemma with a visible argument first, partly applied
-- a record literal as a function's argument
-- a record of a module with a parameter
-- an instance binder
-- and what such a statement is for: its proof, used at a number
-- as a function's argument
-- as a record literal and as a copattern definition
-- binders show only once the family is given
-- converter prints every hidden binder that is not in a declaration's own signature as an
-- Copyright 2026 Anthropic PBC
-- explicit one, so it must expand the value into a λ again.
-- hidden binders nested inside it: Agda stores the value eta-contracted (the bare lemma). The
-- SPDX-License-Identifier: Apache-2.0
-- the hidden binders behind a definition
-- the lemma under a visible λ
-- the same through a pair type whose second component's type is a family applied: the hidden
-- two hidden binders, whose order shows in the type
after : After
after = record { later = λ m → lemma }
AllRefl : Set
AllRefl = {n : ℕ} → n ≡ n
at-one : suc zero ≡ suc zero
at-one = DPair.snd pair {suc zero}
behind : Behind
behind = record { all = lemma }
boxed : Box
boxed = box lemma
byCopattern : Stmt
byLiteral : Stmt
byLiteral = record { every = lemma }
data Box : Set where
data Pair2 : ℕ → ℕ → Set where
instd : Inst
instd = record { inst = lemmaᵢ }
lemma : {n : ℕ} → n ≡ n
lemma = refl
lemmaᵢ : {{n : ℕ}} → n ≡ n
lemmaᵢ = refl
lemma₂ : (m : ℕ) {n : ℕ} → n ≡ n
lemma₂ m = refl
module Contracted where
module M (X : Set) where
nested : DPair ℕ (λ _ → DPair ℕ (λ _ → {n : ℕ} → n ≡ n))
nested = zero , (zero , lemma₂ zero)
open import Base
outM : M.R Bool
outM = record { rf = M.lemX Bool }
pair : Stmt₂
pair = zero , lemma
partly : Stmt
partly = record { every = lemma₂ zero }
record After : Set where
record Behind : Set where
record DPair (A : Set) (B : A → Set) : Set where
record Inst : Set where
record Stmt : Set where
Stmt.every byCopattern = lemma
Stmt₂ : Set
Stmt₂ = DPair ℕ (λ _ → {n : ℕ} → n ≡ n)
two : {a b : ℕ} → Pair2 a b
two {a} {b} = mk2 a b
unbox (box f) = f
unbox : Box → zero ≡ zero
unboxed : zero ≡ zero
unboxed = unbox (box lemma)
unboxed-it : unboxed ≡ refl
unboxed-it = refl
use : ({n : ℕ} → n ≡ n) → zero ≡ zero
use f = f
used : zero ≡ zero
used = use lemma
usedStmt₂ : ℕ
usedStmt₂ = useStmt₂ (suc zero , lemma)
usedStmt₂-it : usedStmt₂ ≡ suc zero
usedStmt₂-it = refl
usedTwo : Pair2 zero (suc zero)
usedTwo = useTwo two
usedTwo-it : usedTwo ≡ mk2 zero (suc zero)
usedTwo-it = refl
useStmt₂ : Stmt₂ → ℕ
useStmt₂ s = DPair.fst s
useTwo : ({a b : ℕ} → Pair2 a b) → Pair2 zero (suc zero)
useTwo f = f
