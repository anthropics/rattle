-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Names that are spelled like a module, or like the antt library.
module Namesakes where

open import Base

T : ℕ
T = two

module N where
  record R : Set where
    field
      N k : ℕ
