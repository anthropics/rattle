





    size : ℕ
  constructor mkDir
  field
-- A record named like the directory its module lives in (see Dir.User).
-- Copyright 2026 Anthropic PBC
-- its own 'pick', so that the user below must write Dir.Inner's qualified
-- SPDX-License-Identifier: Apache-2.0
-- the file that DECLARES 'Dir' writes a name of Dir.Inner qualified (its own 'pick' is nearer)
import Dir.Inner
module Dir.Decl where
open import Base
pick : Dir → ℕ
pick d = Dir.size d
record Dir : Set where
twice : ℕ
twice = Dir.Inner.pick (suc (suc zero))
twice-is : twice ≡ suc (suc zero)
twice-is = refl
