-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module UsePerm where

open import Base
open import Perm ℕ Bool

e1 : Either
e1 = inl true

e2 : Either
e2 = inr zero

b1 : Both
b1 = both false (suc zero)

r-b1 : Both.r b1 ≡ suc zero
r-b1 = refl

fromL-e2 : fromL e2 (suc zero) ≡ zero
