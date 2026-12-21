



-- A copied type used short of its parameters: passed as a function.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Through
ListOf : Set → Set
ListOf = Through.List
module Short where
n1 : ListOf ℕ
n1 = Through._∷_ zero Through.[]
open import Base
