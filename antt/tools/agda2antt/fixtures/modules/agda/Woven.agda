-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Named modules that cannot be antt modules.
module Woven where

open import Base

module First where
  a b c : ℕ
  a = one
  b = suc a
  c = suc b

between : ℕ
between = First.b

module Second where
  a b c : ℕ
  a = between
  b = suc a
