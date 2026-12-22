



    amount : ℕ
  constructor mkOwn
  field
-- (see Dir.User: a record named like its directory, and NO variable of that name anywhere)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
get : Own → ℕ
get o = Own.amount o
module Own.Decl where
open import Base
record Own : Set where
