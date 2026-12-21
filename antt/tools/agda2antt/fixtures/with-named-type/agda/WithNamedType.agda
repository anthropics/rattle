-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A 'with' in a function of a section whose parameter is typed through a one-clause NAME. Agda
-- 2.8.0 keeps the name in the type of the with-function it makes for this module; where it writes
-- such a type unfolded (fixtures/slips WithNormalized) the converter does not mind: 'pick' comes
-- out whole either way, and the unit test also edits this module's dump to that shape
-- (../README.md)
module WithNamedType where
open import Base

data T : Set where
  lf   : ℕ → T
  node : T → T → T

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

even? : ℕ → Bool
even? zero          = true
even? (suc zero)    = false
even? (suc (suc n)) = even? n

-- the name, a COPY made by the module application: 'Same k' is 'k ≡ k'
open import Par T using (Same)

module _ (k : ℕ) (s : Same k) where
  -- the with-function calls 'pick' back on a field of the clause's pattern
  pick : T → ℕ → ℕ
  pick (lf v)     a = plus v (plus k a)
  pick (node l r) a with even? a
  ... | true  = pick l (suc a)
  ... | false = pick r (suc (suc a))

one two three : ℕ
one   = suc zero
two   = suc one
three = suc two

-- a = 0 is even: pick l 1; l = node (lf 1) (lf 2), 1 is odd: pick (lf 2) 3 = 2 + (3 + 3) = 8
pick-it : pick three refl (node (node (lf one) (lf two)) (lf zero)) zero ≡ suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
pick-it = refl

-- A 'with' whose branch matches 'refl' and so DETERMINES a variable of the parent's clause: in
