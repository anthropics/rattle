-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A function of a module with parameters whose first own argument is a record of that module:
-- Agda treats it as projection-like and drops the module's parameters from every call of it,
-- also from a call through an applied copy of the inner module.
module Dropped where

open import Base

module Param (Name : Set) (same : Name → Name → Bool) where

  record Ops : Set where
    field
      pick : Name → Name

  module DeclOps (ops : Ops) where

    recName : Name → Name
    recName n = Ops.pick ops n

    presentAt : Name → Name
    presentAt n = recName (recName n)

  module Use (ops : Ops) where
    open DeclOps ops

