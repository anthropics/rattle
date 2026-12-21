-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A where-helper that calls its parent back THROUGH a function-valued field of the clause's
-- pattern ('sumTo (f i) a' under 'sumTo (node f) a'): the clause names that field's hypothesis,
-- which takes the field's own arguments first, and the helper's call goes through it.
module FieldHelper where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

data T : Set where
  lf   : ℕ → T
  node : (ℕ → T) → T

-- 'sumTo (lf v) a' is 2v + a, not symmetric in the field's argument and 'a': exchanged they
-- give another value
sumTo : T → ℕ → ℕ
sumTo (lf v)   a = plus (dbl v) a
sumTo (node f) a = go (suc (suc zero))
  where
  go : ℕ → ℕ
  go i = sumTo (f i) (suc (suc (suc a)))

sumTo-it : sumTo (node lf) zero ≡ suc (suc (suc (suc (suc (suc (suc (zero)))))))
sumTo-it = refl

