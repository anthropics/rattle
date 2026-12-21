-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Another file, which names all of these.
module User where

open import Base
import Above
import Below
import Namesakes
import OnlyRecord
import Other
import Woven

grow : Above.Scale.Size → Above.Scale.Size
grow Above.Scale.small = Above.Scale.large
grow Above.Scale.large = Above.Scale.large

two-modules : plus Above.Scale.one Other.Scale.step ≡ plus two (plus three three)
