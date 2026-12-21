

































  open D (Pack ℕ f2 → ℕ) public
  open D ℕ public
-- 'get' reads the first of d1 and d2 under Twin, the last under TwinL
-- (ReF.Packed.same n a c takes one more argument, the function's own), so the record argument
-- Copyright 2026 Anthropic PBC
-- is the last binder but one, not the last
-- Re-exports InnerOpen's contents from a module with a parameter of its own, the inner modules
-- SPDX-License-Identifier: Apache-2.0
-- still unapplied: Re.Inner.get is a copy of a copy of the field, and takes n, a and b.
-- the same re-export at a FUNCTION type: most copies' types go on past the original's last binder
b0 : Box ℕ
b0 = box zero
c1 : Pack ℕ f2
c1 = pack (suc zero)
c2 : Pack (Pack ℕ f2 → ℕ) fa
c2 = pack (λ _ → two)
d1 : Cell ℕ (suc zero)
d1 = cell (box two)
d2 : Cell ℕ (suc zero)
d2 = cell (box (suc two))
f2 : Box (Box ℕ → ℕ)
f2 = box (λ _ → two)
fa : Box (Box (Pack ℕ f2 → ℕ) → (Pack ℕ f2 → ℕ))
fa = box (λ b → Box.get b)
g : ℕ
g = ReF.Packed.same zero fa c2 c1
g-is : g ≡ two
g-is = refl
h : ℕ
h = ReF.Packed.item {zero} {fa} c2 c1
h-is : h ≡ two
h-is = refl
i : ℕ
i = Re.Packed.item {zero} {f2} c1
i-is : i ≡ suc zero
i-is = refl
import InnerOpen as D
k : ℕ
k = Re.Tagged.twin zero zero t1
k-is : k ≡ two
k-is = refl
m : ℕ
m = Re.Celled.get zero d1
m-is : m ≡ two
m-is = refl
module Re (n : ℕ) where
module ReF (n : ℕ) where
module UseInnerOpen where
open import Base
open import Boxes
q1 = Re.Twin.get zero d1 d2
q1 q2 : ℕ
q1-is : q1 ≡ two
q1-is = refl
q2 = Re.TwinL.get zero d1 d2
q2-is : q2 ≡ suc two
q2-is = refl
s : ℕ
s = Re.Sized.get {zero} {ℕ} b0
s-is : s ≡ zero
s-is = refl
t : ℕ
t = Re.Packed.same zero f2 c1
t-is : t ≡ suc zero
t-is = refl
t1 : Tag ℕ zero
t1 = tag two
two : ℕ
two = suc (suc zero)
v : ℕ
v = Re.Inner.get {zero} {f2} b0
v-is : v ≡ zero
v-is = refl
w : ℕ
w = Re.Inner.got zero f2 b0
w-is : w ≡ zero
w-is = refl
