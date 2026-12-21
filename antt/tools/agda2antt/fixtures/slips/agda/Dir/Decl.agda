-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A record named like the directory its module lives in (see Dir.User).
module Dir.Decl where

open import Base
import Dir.Inner

record Dir : Set where
  constructor mkDir
  field
