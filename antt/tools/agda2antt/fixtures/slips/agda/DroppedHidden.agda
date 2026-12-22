











      pick : Name → Name
    field
    open DeclOps ops
    recName : Name → Name
    recName n = Ops.pick ops n
    thrice : Name → Name
    thrice n = twice (recName n)
    twice : Name → Name
    twice n = recName (recName n)
  module DeclOps (ops : Ops) where
  module Use (ops : Ops) where
  record Ops : Set where
-- As Dropped, with a HIDDEN module parameter before the visible one: Agda drops both from every
-- call of the projection-like function, and the converter writes both back.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module DroppedHidden where
module Param {Name : Set} (tag : Name) where
open import Base
open Param {Name = ℕ} zero
sucOps : Ops
sucOps = record { pick = suc }
thrice-it : Use.thrice sucOps zero ≡ suc (suc (suc zero))
thrice-it = refl
