






  presentAt : Name → Name
  presentAt n = recName (recName n)
  recName : Name → Name
  recName n = NameOps.pick ops n
-- a call of it from outside carries the module's parameters
-- Copyright 2026 Anthropic PBC
-- Inside this module NameOps is a copy that takes BOTH of its parameters, and that copy's type
-- is the only place where 'same' is written once Agda has dropped it from a call of recName:
-- not projection-like (its first argument after the module's parameters is not the record), so
-- SPDX-License-Identifier: Apache-2.0
-- the original record takes 'Name' alone.
module DeclOps (ops : NameOps) where
module DroppedBlock (Name : Set) (same : Name → Name → Bool) where
open import Base
open import Base using (Bool)
open import DroppedDecl Name
runAt : Name → NameOps → Name
runAt n ops = DeclOps.presentAt ops n
