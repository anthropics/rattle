

-- a module WITH A PARAMETER: a name imported from it by module application is a copy
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- the name: 'Same n' is 'n ≡ n'
module Par (A : Set) where
open import Base
Same : ℕ → Set
Same n = n ≡ n
