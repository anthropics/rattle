





-- 'untouched' is admitted.
-- A module that imports types which come out with holes. It names their constructors, so its import
-- Copyright 2026 Anthropic PBC
-- line does; the types are declared all the same, so antt refuses only what depends on them, and
-- SPDX-License-Identifier: Apache-2.0
module LeftOutUse where
open import Base
open import LeftOut
q : Sq
q = sq zero refl
r : E2
r = e2 lzero
t : D lzero
t = d (c ℕ)
untouched : ℕ
untouched = suc zero
z : W
z = w0 zero
