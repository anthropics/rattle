



    inside : ℕ
  constructor box
  field
  once = inside
  once twice thrice : ℕ
  thrice = plus inside twice
  twice = plus inside once
-- A file that declares a record with definitions, and nothing else.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module OnlyRecord where
open import Base
record Box : Set where
