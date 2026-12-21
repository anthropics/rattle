





    c : x0 ≡ x
    d : x ≡ zero
    x : ℕ
    x : ℕ
  field
  field
-- Copyright 2026 Anthropic PBC
-- import came out 'c : … x x', field ≡ field, a record antt admitted. 'use' fits the right
-- IMPORTED name spelled like a field must be printed qualified there: 'c : x0 ≡ x' with x0 the
-- Inside a record declaration antt reads a bare name as the earlier field of that name, so an
-- SPDX-License-Identifier: Apache-2.0
-- type only. 'U' has an unnamed parameter, which the converter itself would print 'x'.
module FieldImport where
mu : U (suc zero)
mu = record { x = zero ; d = refl }
open import Base
open import FieldImportDep renaming (x to x0)
record R : Set where
record U (_ : ℕ) : Set where
use : (r : R) → x0 ≡ R.x r
use r = R.c r
