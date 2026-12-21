















    semOf : ℕ → okS zero
    semOf _ = pt M
    twice : ℕ → okS zero
    twice n = semOf (suc n)
  admOf : ℕ → ℕ
  admOf n = suc n
  constructor str
  field pt : okS zero
  module S2 = Sem
  module Sem {okS : ℕ → Set} (M : Str okS) where
  open Defs N
  open Orig N public
  use : ℕ → okS zero
  use n = Sem.semOf M n
  use2 : {okS′ : ℕ → Set} → Str okS′ → ℕ → okS′ zero
  use2 M′ n = S2.twice M′ (admOf n)
-- a copy called directly: the instance holds 'str five', the call passes 'str seven'
-- A FUNCTION copied by a module application. 'Sem' has a hidden parameter okS and 'User', which
-- another structure, given where the copy's hidden okS stands
-- Copyright 2026 Anthropic PBC
-- in 'User''s copies of 'semOf' and 'twice', and then writes those clauses out (src/eta.rs).
-- opens it through 'Defs', has an okS of its own, so the converter writes the hidden one explicit
-- SPDX-License-Identifier: Apache-2.0
-- the applying module's own structure
Const : ℕ → Set
Const _ = ℕ
copy-it : I.S2.twice {okS = Const} (str seven) five ≡ seven
copy-it = refl
five  = suc (suc (suc (suc (suc zero))))
five seven : ℕ
module Defs (N : Set) where
module FunCopy where
module I = User Bool Const (str five)
module Orig (N : Set) where
module User (N : Set) (okS : ℕ → Set) (M : Str okS) where
open import Base
open Str
record Str (okS : ℕ → Set) : Set where
seven = suc (suc five)
use-it : I.use zero ≡ five
use-it = refl
use2-it : I.use2 {okS′ = Const} (str seven) zero ≡ seven
use2-it = refl
