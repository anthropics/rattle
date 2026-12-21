-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A FUNCTION copied by a module application. 'Sem' has a hidden parameter okS and 'User', which
-- opens it through 'Defs', has an okS of its own, so the converter writes the hidden one explicit
-- in 'User''s copies of 'semOf' and 'twice', and then writes those clauses out (src/eta.rs).
module FunCopy where
open import Base

record Str (okS : ℕ → Set) : Set where
  constructor str
  field pt : okS zero
open Str

module Orig (N : Set) where
  module Sem {okS : ℕ → Set} (M : Str okS) where
    semOf : ℕ → okS zero
    semOf _ = pt M

    twice : ℕ → okS zero
    twice n = semOf (suc n)

module Defs (N : Set) where
  open Orig N public

  admOf : ℕ → ℕ
  admOf n = suc n

module User (N : Set) (okS : ℕ → Set) (M : Str okS) where
  open Defs N
