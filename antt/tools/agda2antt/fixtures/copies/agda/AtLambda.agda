



-- Applied at a λ: the original's parameter stands applied in a constructor's type.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module AtLambda where
open import Base
open import ParamF (λ X → X)
unwrap-w : unwrap w ≡ suc zero
unwrap-w = refl
w : Wrap
w = wrap (suc zero)
