-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Re-exports InnerOpen's contents from a module with a parameter of its own, the inner modules
-- still unapplied: Re.Inner.get is a copy of a copy of the field, and takes n, a and b.
module UseInnerOpen where

open import Base
open import Boxes
import InnerOpen as D

module Re (n : ℕ) where
  open D ℕ public

two : ℕ
two = suc (suc zero)

f2 : Box (Box ℕ → ℕ)
f2 = box (λ _ → two)

b0 : Box ℕ
b0 = box zero

c1 : Pack ℕ f2
c1 = pack (suc zero)

-- the same re-export at a FUNCTION type: most copies' types go on past the original's last binder
-- (ReF.Packed.same n a c takes one more argument, the function's own), so the record argument
-- is the last binder but one, not the last
module ReF (n : ℕ) where
  open D (Pack ℕ f2 → ℕ) public

fa : Box (Box (Pack ℕ f2 → ℕ) → (Pack ℕ f2 → ℕ))
fa = box (λ b → Box.get b)

c2 : Pack (Pack ℕ f2 → ℕ) fa
c2 = pack (λ _ → two)

g : ℕ
g = ReF.Packed.same zero fa c2 c1

h : ℕ
h = ReF.Packed.item {zero} {fa} c2 c1

t1 : Tag ℕ zero
t1 = tag two

k : ℕ
k = Re.Tagged.twin zero zero t1

d1 : Cell ℕ (suc zero)
d1 = cell (box two)

m : ℕ
m = Re.Celled.get zero d1

