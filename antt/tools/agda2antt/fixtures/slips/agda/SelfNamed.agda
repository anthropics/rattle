





    a : ℕ
    b : ℕ
  a : ℕ
  a = suc (suc zero)
  field
-- 'self′-b = self-a'. 'g-it' states Agda's value.
-- capture it ('self-b = self-a' would read the field a), so the block's word is primed:
-- Copyright 2026 Anthropic PBC
-- field f; the definition 'a' of a module called 'self' is spelled 'self-a' too. The block would
-- SPDX-License-Identifier: Apache-2.0
-- The converter writes a copattern definition with a where block that binds 'self-f' for every
g : ℕ → R
g-it : R.b (g zero) ≡ suc (suc zero)
g-it = refl
module self where
module SelfNamed where
open import Base
R.a (g y) = zero
R.b (g y) = self.a
record R : Set where
