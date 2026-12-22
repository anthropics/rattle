















      pick : Name → Name
    field
    open DeclOps ops
    presentAt : Name → Name
    presentAt n = recName (recName n)
    recName : Name → Name
    recName n = Ops.pick ops n
    twice : Name → Name
    twice n = presentAt (recName n)
  module DeclOps (ops : Ops) where
  module Use (ops : Ops) where
  record Ops : Set where
-- (a call of presentAt itself from out here, at a closed record of the ORIGINAL type, would
-- A function of a module with parameters whose first own argument is a record of that module:
-- Agda treats it as projection-like and drops the module's parameters from every call of it,
-- also from a call through an applied copy of the inner module.
-- Copyright 2026 Anthropic PBC
-- have its second parameter written nowhere in Agda's term, so the equation goes through
-- runAt, which keeps its parameters)
-- SPDX-License-Identifier: Apache-2.0
-- the same through a record opened from a module with fewer parameters (DroppedBlock)
import DroppedBlock
import DroppedDecl
module Dropped where
module Param (Name : Set) (same : Name → Name → Bool) where
open import Base
open Param ℕ sameℕ
present-it : DroppedBlock.runAt ℕ sameℕ zero sucOps′ ≡ suc (suc zero)
present-it = refl
sameℕ : ℕ → ℕ → Bool
sameℕ _    _    = false
sameℕ zero zero = true
sucOps : Ops
sucOps = record { pick = suc }
sucOps′ : DroppedDecl.NameOps ℕ
sucOps′ = record { pick = suc }
twice-it : Use.twice sucOps zero ≡ suc (suc (suc zero))
twice-it = refl
