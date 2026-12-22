




















  badV  : {n : ℕ} → Empty → V n
  go : Bool → ℕ
  go : Bool → ℕ
  go : Bool → ℕ → ℕ
  go false = g1 (suc (suc w)) i h
  go false = g2 (suc (suc w)) i h
  go false z = suc (late n h z)
  go true  = zero
  go true  = zero
  go true  z = late n h (suc z)
  leaf : (m : ℕ) → U (double m)
  leafV : (m : ℕ) → V (double m)
  node : {n : ℕ} → U n → U n
  nodeV : {n : ℕ} → V n → V n
  where
  where
  where
  wl : W true
  wl2 : (b : Bool) → W2 (not b)
  wn : {b : Bool} → W b → W b
  wn2 : {b : Bool} → W2 b → W2 b
-- A data type one of whose constructors ends at an index that is a definition applied, stuck on
-- an absurd clause with fewer patterns than the others: it is padded when printed, and the
-- an argument that only the index variable's TYPE mentions is one the hypothesis takes, in the
-- an argument that the clauses do not bind stays in the goal: in the call of the hypothesis it
-- comes after the equalities
-- Copyright 2026 Anthropic PBC
-- one equality for each: the converter writes that form of the call.
-- plain form (g1) and in the equation form (g2); the recursive call varies it
-- SPDX-License-Identifier: Apache-2.0
-- the constructor's own field. antt makes every match on such a type by index equations, and
-- the induction hypothesis a clause names then takes the matched type's index, the field and
-- the recursive call stands below a 'with', so it goes through the clause's named hypothesis
-- third argument is one the clauses bind, so it comes before the equalities
... | false = suc (depth n h)
... | false = suc (shortAbs n h (suc z))
... | true  = depth n h
... | true  = shortAbs n h z
data Empty : Set where
data U : ℕ → Set where
data V : ℕ → Set where
data W : Bool → Set where
data W2 : Bool → Set where
depth : (n : ℕ) → U n → ℕ
depth _ (leaf m) = m
depth n (node h) with isZero n
depth-it : depth (suc (suc zero)) (node (node (leaf (suc zero)))) ≡ suc (suc (suc zero))
depth-it = refl
double (suc n) = suc (suc (double n))
double : ℕ → ℕ
double zero    = zero
g1 : (w : ℕ) (i : K w) → W i → ℕ
g1 w .true wl = w
g1 w i (wn h) = go (isZero w)
g1-it : g1 (suc zero) true (wn (wn wl)) ≡ suc (suc (suc (suc (suc zero))))
g1-it = refl
g2 : (w : ℕ) (i : K w) → W2 i → ℕ
g2 w .(not b) (wl2 b) = w
g2 w i (wn2 h) = go (isZero w)
g2-it : g2 (suc zero) false (wn2 (wn2 (wl2 true))) ≡ suc (suc (suc (suc (suc zero))))
g2-it = refl
isZero (suc _) = false
isZero : ℕ → Bool
isZero zero    = true
K : ℕ → Set
K _ = Bool
late : (n : ℕ) → U n → ℕ → ℕ
late n (leaf m) = λ z → z
late n (node h) = go (isZero n)
late-it : late (suc (suc zero)) (node (node (leaf (suc zero)))) zero ≡ suc (suc zero)
late-it = refl
module Equations where
not : Bool → Bool
not false = true
not true  = false
open import Base
shortAbs : (n : ℕ) → V n → ℕ → ℕ
shortAbs n (badV ())
shortAbs n (leafV m) z = m
shortAbs n (nodeV h) z with isZero n
shortAbs-it : shortAbs (suc (suc zero)) (nodeV (nodeV (leafV (suc zero)))) zero ≡ suc (suc (suc zero))
shortAbs-it = refl
