




-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- the copy stands for: reflection shows its term with the ORIGINAL's one parameter first
-- the original's OTHER constructor, written in this module after the open and at the type that
import PV
module UV2 where
open import Base
open PV (suc (suc zero)) using (one; snd)
t : ℕ
t = snd (one zero)
t-is : t ≡ zero
t-is = refl
w : PV.T (suc (suc zero))
w = PV.two zero (suc zero)
