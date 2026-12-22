


-- an operator one of whose name parts PartOwn has as a constructor of its own
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
_and_ : Bool → Bool → Bool
false and b = false
infixr 6 _and_
module PartOp where
open import Base
true  and b = b
