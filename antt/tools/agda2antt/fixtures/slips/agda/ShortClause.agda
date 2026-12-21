-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The clauses of one function bind different numbers of arguments (Agda allows it where the
-- type ends in a function type), and a constructor pattern stands last in the longer ones, so
-- their extra arguments cannot move to the right-hand side: the shorter clause gets fresh
-- variables for the arguments it does not bind and its right-hand side is applied to them
-- ('pick zero = λ a b → a' comes out as 'pick zero x x′ = x': the application is reduced). antt
-- wants every clause of a function to bind the same number and said NotExactSplit.
module ShortClause where

open import Base

pick : ℕ → ℕ → ℕ → ℕ
pick zero          = λ a b → a
pick (suc n) a zero    = n
pick (suc n) a (suc b) = b

pick-short : pick zero (suc zero) zero ≡ suc zero
pick-short = refl

pick-long : pick (suc (suc zero)) zero zero ≡ suc zero
pick-long = refl

-- the longer clause is an ABSURD one, whose absurd pattern stands last and cannot be cut
data Two : Set where
  a b : Two

data Only-a : Two → Set where
