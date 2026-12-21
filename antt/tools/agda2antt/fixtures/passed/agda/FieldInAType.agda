-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module FieldInAType where
open import Pre

record Dp : Set where
  field
    ix : ℕ
    tg : Tag ix
    ls : L
open Dp public

