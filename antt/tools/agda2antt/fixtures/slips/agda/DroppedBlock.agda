-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Inside this module NameOps is a copy that takes BOTH of its parameters, and that copy's type
-- is the only place where 'same' is written once Agda has dropped it from a call of recName:
-- the original record takes 'Name' alone.
open import Base using (Bool)

module DroppedBlock (Name : Set) (same : Name → Name → Bool) where

open import Base
open import DroppedDecl Name

