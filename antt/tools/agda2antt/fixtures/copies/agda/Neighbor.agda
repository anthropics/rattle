















    fst0 : A
    inner : Fn A Z
    open R c public
    open R c public
    open R c public
  -- is left out of its clause
  -- the record alone: the copy under Re has as many binders left as R's app has, so nothing
  field
  field app : (c : A) → Z
  module Alone (c : R B ℕ) where
  module Inner (y : R (R B ℕ) (B → ℕ)) (c : R B ℕ) where
  module Inner {y : R (R B ℕ) (B → ℕ)} (c : R B ℕ) where
  open D ℕ public
  open DV ℕ public
  open Fn inner public
-- a record that opens its field's record publicly inside itself: R's module has an 'app' of its own
-- An inner module with a parameter of the record's own type right before the record it opens:
-- both and calls R's at c, which tells src/dropped.rs that c is the record under Re and ReV.
-- c0's function gives one, y0's gives three
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- the neighbor y hidden
-- the neighbor y visible: with y taken for the record, the copy's clause as Agda stores it
-- type-checks too (R's second parameter is a function type that takes the extra argument)
-- types alone cannot tell which a copy's clause is about. Inner's own 'app' (a copy of R's) binds
c0 : R ℕ ℕ
c0 = record { fst0 = zero ; inner = record { app = λ _ → one } }
module D (B : Set) where
module DV (B : Set) where
module Neighbor where
module Re (n : ℕ) where
module ReV (n : ℕ) where
one = suc zero
one three : ℕ
open import Base
record Fn (A Z : Set) : Set where
record R (A Z : Set) : Set where
three = suc (suc (suc zero))
u = Re.Alone.app zero c0 zero
u-is : u ≡ one
u-is = refl
v = Re.Inner.app zero {y0} c0 zero
v w u : ℕ
v-is : v ≡ one
v-is = refl
w = ReV.Inner.app zero y0 c0 zero
w-is : w ≡ one
w-is = refl
y0 : R (R ℕ ℕ) (ℕ → ℕ)
y0 = record { fst0 = c0 ; inner = record { app = λ _ _ → three } }
