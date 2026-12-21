-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A module that imports types which come out with holes. It names their constructors, so its import
-- line does; the types are declared all the same, so antt refuses only what depends on them, and
-- 'untouched' is admitted.
module LeftOutUse where
open import Base
open import LeftOut

z : W
z = w0 zero
