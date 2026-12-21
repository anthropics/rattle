-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Clauses that take more arguments than the declared type shows, because the type ends in a
-- defined name that unfolds to a function type. Where one clause has a variable at such an
-- argument and another matches on it, the clauses must still be printed with the same arguments.
module Arity where

open import Base

data Bits : Set where
  []  : Bits
  _∷_ : Bool → Bits → Bits

Pat : Set
Pat = ℕ → Bool

lookupP : Bits → Pat
lookupP []       i       = true
lookupP (b ∷ bs) zero    = b
lookupP (b ∷ bs) (suc i) = lookupP bs i

lookupP-it : lookupP (false ∷ (true ∷ [])) (suc zero) ≡ true
lookupP-it = refl

-- two arguments more than the type shows: a match on the first of them, and on the last
Pat2 : Set
Pat2 = ℕ → ℕ → Bool

look2 : Bits → Pat2
