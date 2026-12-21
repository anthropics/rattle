




-- Applied at an argument that is itself a copy.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Param
lengths (x L.∷ xs) = N.length x N.∷ lengths xs
lengths : L.List → N.List
lengths L.[]       = N.[]
lengths-nested : N.length (lengths nested) ≡ suc zero
lengths-nested = refl
module AtCopy where
nested : L.List
nested = (zero N.∷ N.[]) L.∷ L.[]
open import Base
private module L = Param N.List
private module N = Param ℕ
