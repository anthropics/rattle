-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- As Dropped, with a HIDDEN module parameter before the visible one: Agda drops both from every
-- call of the projection-like function, and the converter writes both back.
module DroppedHidden where

open import Base

module Param {Name : Set} (tag : Name) where

  record Ops : Set where
    field
      pick : Name → Name

  module DeclOps (ops : Ops) where

    recName : Name → Name
