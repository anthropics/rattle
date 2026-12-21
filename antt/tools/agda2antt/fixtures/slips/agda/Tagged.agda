




  hold : {item : ℕ} → Same item → Holder
  mk : {item : ℕ} → Bool → Tagged
  same : (n : ℕ) → Same n
-- Constructors with a hidden field named item. No constructor called item is in scope here.
-- Copyright 2026 Anthropic PBC
-- here the field stays hidden in antt too: the index determines it
-- SPDX-License-Identifier: Apache-2.0
data Holder : Set where
data Same : ℕ → Set where
data Tagged : Set where
module Tagged where
open import Base
