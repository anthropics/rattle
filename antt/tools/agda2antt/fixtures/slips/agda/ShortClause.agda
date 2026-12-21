













  a b : Two
  ev es : ℕ → E
  isv : ∀ {j} → IsV (ev j)
  only : Only-a a
-- ('pick zero = λ a b → a' comes out as 'pick zero x x′ = x': the application is reduced). antt
-- arguments) and the absurd ones end in their absurd pattern (which cannot move): the clause
-- Copyright 2026 Anthropic PBC
-- function type, every clause binds the same number of arguments, the one with a body ends in
-- SPDX-License-Identifier: Apache-2.0
-- The clauses of one function bind different numbers of arguments (Agda allows it where the
-- the longer clause is an ABSURD one, whose absurd pattern stands last and cannot be cut
-- the shape: the type ends in a DEFINED type that ends in a
-- their extra arguments cannot move to the right-hand side: the shorter clause gets fresh
-- type ends in a function type), and a constructor pattern stands last in the longer ones, so
-- variables (which the converter moves to a λ on the right, past the declared type's own
-- variables for the arguments it does not bind and its right-hand side is applied to them
-- wants every clause of a function to bind the same number and said NotExactSplit.
-- with a body keeps its patterns then
choose : (t : Two) → ℕ → Only-a t → ℕ
choose a     = λ n _ → n
choose b n ()
choose-is : choose a (suc zero) only ≡ suc zero
choose-is = refl
data E : Set where
data IsV : E → Set where
data Only-a : Two → Set where
data Two : Set where
module ShortClause where
open import Base
pick (suc n) a (suc b) = b
pick (suc n) a zero    = n
pick : ℕ → ℕ → ℕ → ℕ
pick zero          = λ a b → a
pick-long : pick (suc (suc zero)) zero zero ≡ suc zero
pick-long = refl
pick-short : pick zero (suc zero) zero ≡ suc zero
pick-short = refl
Q : ℕ → Set
Q n = (e : E) → ℕ → IsV e → ℕ
sf : (n : ℕ) → Q n
sf n (es _) s ()
sf n (ev j) s eq = j
sf-is : sf zero (ev (suc zero)) zero isv ≡ suc zero
sf-is = refl
