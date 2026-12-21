-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The fixture's own naturals, booleans and equality: no builtin is used, so that the emitted
-- text does not depend on where Agda keeps its primitive modules.
module Base where

data ℕ : Set where
  zero : ℕ
