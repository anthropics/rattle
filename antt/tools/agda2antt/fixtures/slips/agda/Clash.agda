-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Clauses that match mk or hold, whose hidden field Agda names the variable for after the
-- field's binder (item), where the constructor item is in scope: the variable must not be
-- printed under the constructor's name.
module Clash where

open import Base
open import Tagged
open import Shelf

weigh : Tagged → Shelf → ℕ
weigh (mk b) (item n) = n
weigh (mk b) empty    = zero

hidden : Tagged → Shelf → ℕ
hidden (mk {k} b) (item n) = k
hidden (mk {k} b) empty    = k

-- the field stays hidden: the variable is printed beside its label
held : Holder → Shelf → ℕ
held (hold s) (item n) = n
held (hold s) empty    = zero

