




    a : ℕ
    b : ℕ
  field
-- As SelfNamed, with the definition spelled 'self-a' IMPORTED: the converter asks whether any
-- block's word: 'self′-b = self-a'. 'g-it' states Agda's value.
-- Copyright 2026 Anthropic PBC
-- definition in the dumps is so spelled, which is all that an import can bring, and primes the
-- SPDX-License-Identifier: Apache-2.0
g : ℕ → R
g-it : R.b (g zero) ≡ suc (suc zero)
g-it = refl
module SelfImported where
open import Base
open import SelfImportedDep
R.a (g y) = zero
R.b (g y) = self.a
record R : Set where
