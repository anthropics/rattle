







  constructor one
  constructor tag
-- 'record {  }', its pattern binds and splits nothing, and it has η)
-- A declared record with NO fields: a declaration like any other for antt (its element is
-- a pattern on the constructor binds nothing
-- converter drops the hidden argument A at a call, expecting the visible argument's type to fix it
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- the element, by its constructor
-- with a parameter. No equation 'untag tag ≡ zero' here: nothing in 'tag' fixes A, and the
-- η: every element is the constructor
el : One
el = one
eta : (x : One) → x ≡ one
eta x = refl
module EmptyRecord where
open import Base
pick : One → ℕ → ℕ
pick one n = suc n
pick-it : pick el (suc zero) ≡ suc (suc zero)
pick-it = refl
record One : Set where
record Tag (A : Set) : Set where
untag : {A : Set} → Tag A → ℕ
untag tag = zero
