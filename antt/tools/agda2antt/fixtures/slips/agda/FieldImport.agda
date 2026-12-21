-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Inside a record declaration antt reads a bare name as the earlier field of that name, so an
-- IMPORTED name spelled like a field must be printed qualified there: 'c : x0 ≡ x' with x0 the
-- import came out 'c : … x x', field ≡ field, a record antt admitted. 'use' fits the right
-- type only. 'U' has an unnamed parameter, which the converter itself would print 'x'.
module FieldImport where

open import Base
open import FieldImportDep renaming (x to x0)

record R : Set where
  field
