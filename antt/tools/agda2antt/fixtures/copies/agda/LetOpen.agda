




-- A module application inside a type and inside a term.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Param
length-t : (let open Param ℕ in length t) ≡ suc zero
length-t = refl
module LetOpen where
open import Base
T : Set
t : T
t = let open Param ℕ in zero ∷ []
T = let open Param ℕ using (List) in List
