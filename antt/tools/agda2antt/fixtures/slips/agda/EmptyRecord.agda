-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A declared record with NO fields: a declaration like any other for antt (its element is
-- 'record {  }', its pattern binds and splits nothing, and it has η)
module EmptyRecord where
open import Base

record One : Set where
  constructor one

-- the element, by its constructor
el : One
el = one

-- a pattern on the constructor binds nothing
pick : One → ℕ → ℕ
