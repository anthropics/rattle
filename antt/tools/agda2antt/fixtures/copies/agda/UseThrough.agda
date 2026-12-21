



-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
length-one : length one ≡ suc zero
length-one = refl
module UseThrough where
one : List
one = zero ∷ []
open import Base
open import Through ℕ
