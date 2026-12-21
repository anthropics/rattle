-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module Base where

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ
