-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A directory 'Dir' and a record called 'Dir'.
-- antt reads the first part of a qualified name 'Dir.Inner.pick' as the
-- nearer 'Dir' where a file declares or imports something of that spelling, and refuses an
-- import of 'Dir.Inner' beside an unqualified 'Dir' ("'Dir' already names something here … so
-- 'Dir.Inner.…' would be read two ways; choose another alias"); a VARIABLE called 'Dir' hides
-- the modules in its scope in the same way. Every module whose name begins with such a part is imported under
-- an alias, 'import Dir.Inner as Dir⋅Inner using (…)', and written 'Dir⋅Inner.pick' where it
-- is written qualified.
module Dir.User where

open import Base
open import Dir.Decl
import Dir.Inner
import Nest.Leaf
open import Own.Decl
import Own.Other

d : Dir
d = mkDir (suc (suc zero))

-- both 'pick's: Dir.Decl's bare, Dir.Inner's qualified
both : ℕ
both = Dir.Inner.pick (pick d)

both-is : both ≡ suc (suc zero)
both-is = refl

uses-one : ℕ
uses-one = Dir.Inner.one
