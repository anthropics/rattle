





    d : Pr.p1 p ≡ zero → D
    p1 : ℕ
    p2 : ℕ
  constructor mkPr
  data D : Set where
  field
-- A module applied at a record-constructor value, with a type that projects from it: Agda shows
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- the copy's types with the projection computed.
dd : D
dd = d refl
module AtValue where
module M (p : Pr) where
open import Base
open M (mkPr zero (suc zero))
record Pr : Set where
