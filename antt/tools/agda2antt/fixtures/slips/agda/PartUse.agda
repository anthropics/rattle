







-- antt reads a bare 'then' beside 'if_then_else_' as the operator's name part ("`then` is a name
-- Copyright 2026 Anthropic PBC
-- part of `if_then_else_` and cannot stand here"), so an imported name spelled like one is
-- pattern too: 'PartName.else'
-- SPDX-License-Identifier: Apache-2.0
-- written qualified, as the Agda source has it here: 'PartName.then', and a data constructor in a
e : ℕ
e = PartName.then (if true then zero else suc zero)
e-it : e ≡ suc zero
e-it = refl
if false then x else y = y
if true then x else y = x
if_then_else_ : Bool → ℕ → ℕ → ℕ
import PartName
module PartUse where
open import Base
pick : PartName.D → ℕ
pick PartName.else  = zero
pick PartName.other = suc zero
pick-it : pick PartName.else ≡ zero
pick-it = refl
pick-it′ : pick PartName.other ≡ suc zero
pick-it′ = refl
