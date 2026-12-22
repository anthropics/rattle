


  a : ℕ
  a = suc (suc zero)
-- a module with a submodule called 'self' for SelfImported to import: its 'a' is spelled 'self-a'
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module self where
module SelfImportedDep where
open import Base
