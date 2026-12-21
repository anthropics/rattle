-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A data type one of whose constructors ends at an index that is a definition applied, stuck on
-- the constructor's own field. antt makes every match on such a type by index equations, and
-- the induction hypothesis a clause names then takes the matched type's index, the field and
-- one equality for each: the converter writes that form of the call.
module Equations where

open import Base

double : ℕ → ℕ
double zero    = zero
double (suc n) = suc (suc (double n))

isZero : ℕ → Bool
isZero zero    = true
isZero (suc _) = false

data U : ℕ → Set where
  leaf : (m : ℕ) → U (double m)
  node : {n : ℕ} → U n → U n

-- the recursive call stands below a 'with', so it goes through the clause's named hypothesis
depth : (n : ℕ) → U n → ℕ
depth _ (leaf m) = m
depth n (node h) with isZero n
... | true  = depth n h
... | false = suc (depth n h)

depth-it : depth (suc (suc zero)) (node (node (leaf (suc zero)))) ≡ suc (suc (suc zero))
depth-it = refl

-- an argument that the clauses do not bind stays in the goal: in the call of the hypothesis it
-- comes after the equalities
late : (n : ℕ) → U n → ℕ → ℕ
late n (leaf m) = λ z → z
late n (node h) = go (isZero n)
  where
  go : Bool → ℕ → ℕ
  go true  z = late n h (suc z)
  go false z = suc (late n h z)

late-it : late (suc (suc zero)) (node (node (leaf (suc zero)))) zero ≡ suc (suc zero)
late-it = refl

-- an absurd clause with fewer patterns than the others: it is padded when printed, and the
-- third argument is one the clauses bind, so it comes before the equalities
data Empty : Set where

data V : ℕ → Set where
  leafV : (m : ℕ) → V (double m)
