-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Functions with an INLINE pragma whose bodies look like what Agda elaborates the name of a function
-- it treats like a field to. They are ordinary functions and stay as written.
module Inlined where

open import Base

data Wrap (A : Set) : Set where
  wrap : A → Wrap A

unw : {A : Set} → Wrap A → A
unw (wrap x) = x
