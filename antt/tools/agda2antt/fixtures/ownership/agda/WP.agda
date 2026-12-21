


         f = λ { (PV.one a) → a ; (PV.two a b) → b }
     in f (PV.two zero (suc zero))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import PV
module WP where
open import Base
pl : ℕ
pl = let f : PV.T (suc zero) → ℕ
