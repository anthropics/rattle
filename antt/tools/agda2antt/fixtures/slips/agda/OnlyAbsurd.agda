








  tt : ⊤
-- A function ALL of whose clauses are absurd, of unlike lengths: the result type '¬ T a' is a
-- a use: from 'T (not true)', which is ⊥, anything
-- clause's length; antt takes the third pattern through the unfolding of '¬ T a'.
-- Copyright 2026 Anthropic PBC
-- Every clause is brought to the longest
-- function type, so Agda lets the second clause take one more argument than the first. antt
-- SPDX-License-Identifier: Apache-2.0
-- T-not has 3 explicit argument patterns but clause 1 has 2').
-- wants every clause of one function to take the same arguments ('NotExactSplit: clause 2 of
data ⊤ : Set where
data ⊥ : Set where
module OnlyAbsurd where
not : Bool → Bool
not false = true
not true = false
open import Base
T : Bool → Set
T false = ⊥
T true = ⊤
T-not : ∀ a → T (not a) → ¬ T a
T-not false _ ()
T-not true ()
use : T (not true) → T true → ⊥
use p q = T-not true p q
¬ A = A → ⊥
¬_ : Set → Set
