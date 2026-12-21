-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Applied twice at different arguments in one module: both copies are the one original, at ℕ
-- and at Bool.
module Twice where

open import Base
import Param
private module N = Param ℕ
private module B = Param Bool
