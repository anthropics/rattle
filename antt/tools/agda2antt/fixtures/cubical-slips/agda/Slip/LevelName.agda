-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
-- A term variable bound BEFORE a level of the same name: Agda lets the later binder shadow the
-- earlier ('(j : ℕ) {j : Level}'). antt
-- writes every level parameter in front of the binders ('f {j} : (j : Nat) → …') and lets no
-- term variable be spelled like a level parameter in scope ('Scope: `j` is a level parameter
-- here'). So a term variable keeps off every level parameter
-- of its signature: the binder ('f'), the clause's own name for it ('g2'), and a binder inside
-- an earlier binder's type ('f5').
module Slip.LevelName where

open import Cubical.Foundations.Prelude
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

f : (j : ℕ) {j : Level} (A : Type j) → A → A
f _ A a = a

use : ℕ
use = f zero ℕ (suc zero)
