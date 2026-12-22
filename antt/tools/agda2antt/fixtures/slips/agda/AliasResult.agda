

















  []  : List A
  _∷_ : A → List A → List A
  go : Bool → Bool → ℕ
  go false = λ b → suc (pick2 n h true b)
  go true  = pick2 n h false
  leaf : (m : ℕ) → U (double m)
  node : {n : ℕ} → U n → U n
  where
-- a 'with': that variable stays a pattern (a with-function is lifted over it), where without
-- a name for a function type
-- bind past the declared binders, comes before the equalities in the call of the hypothesis
-- converter finds the matched argument's position in the signature with that type unfolded.
-- Copyright 2026 Anthropic PBC
-- eqList's declared result type, Cmp (List A), is a name for a function type, so its clauses match
-- every clause ends in a variable past the declared binders, and the recursive call stands under
-- far as the clauses go, and the last argument is an ordinary application after the equalities
-- helpers such trailing variables are bound by a λ on the right
-- SPDX-License-Identifier: Apache-2.0
-- the result type has one binder more than the clauses bind: the signature is unfolded only as
-- the same where antt makes the match by index equations: the third argument, which the clauses
-- two arguments past the signature's binders; its recursive call stands under a 'with'. The
... | false = false
... | false = suc (lateB n h z)
... | false = suc (pick n h true)
... | true  = eqList c xs ys
... | true  = lateB n h (suc z)
... | true  = pick n h false
BoolFn : Set
BoolFn = Bool → ℕ
BoolFn2 : Set
BoolFn2 = Bool → Bool → ℕ
Cmp : Set → Set
Cmp A = A → A → Bool
data List (A : Set) : Set where
data U : ℕ → Set where
double (suc n) = suc (suc (double n))
double : ℕ → ℕ
double zero    = zero
eqList : {A : Set} → Cmp A → Cmp (List A)
eqList c (x ∷ xs) (y ∷ ys) with c x y
eqList c (x ∷ xs) []       = false
eqList c []       (y ∷ ys) = false
eqList c []       []       = true
eqList-it : eqList eqℕ (zero ∷ suc zero ∷ []) (zero ∷ suc zero ∷ []) ≡ true
eqList-it = refl
eqℕ (suc _) zero    = false
eqℕ (suc m) (suc n) = eqℕ m n
eqℕ : Cmp ℕ
eqℕ zero    (suc _) = false
eqℕ zero    zero    = true
infixr 5 _∷_
isZero (suc _) = false
isZero : ℕ → Bool
isZero zero    = true
lateB : (n : ℕ) → U n → NatFn
lateB n (leaf m) z = z
lateB n (node h) z with isZero n
lateB-it : lateB (suc (suc zero)) (node (node (leaf (suc zero)))) zero ≡ suc (suc zero)
lateB-it = refl
module AliasResult where
NatFn : Set
NatFn = ℕ → ℕ
open import Base
pick : (n : ℕ) → U n → BoolFn
pick n (leaf m) false = zero
pick n (leaf m) true  = m
pick n (node h) false = zero
pick n (node h) true  with isZero n
pick-it : pick (suc (suc zero)) (node (node (leaf (suc zero)))) true ≡ suc (suc (suc zero))
pick-it = refl
pick2 : (n : ℕ) → U n → BoolFn2
pick2 n (leaf m) false = λ _ → zero
pick2 n (leaf m) true  = λ _ → m
pick2 n (node h) false = λ _ → zero
pick2 n (node h) true  = go (isZero n)
pick2-it : pick2 (suc (suc zero)) (node (node (leaf (suc zero)))) true true ≡ suc (suc (suc zero))
pick2-it = refl
