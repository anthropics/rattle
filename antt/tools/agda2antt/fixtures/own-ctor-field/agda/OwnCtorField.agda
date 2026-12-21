





    c : Sub.x ≡ x
    x : Sub.T
    x y : T
  data T : Set where
  field
  w : let U = W in {W : ℕ} → W ≡ zero → U
-- against a hidden argument of its spelling, and a type under such an argument in its own declaration.
-- Copyright 2026 Anthropic PBC
-- See ../README.md: an own constructor of a named submodule against a later record's field and
-- SPDX-License-Identifier: Apache-2.0
data W : Set where
f : {x : Sub.T} → x ≡ Sub.x → ℕ
f p = zero
module OwnCtorField where
module Sub where
open import Base
record R : Set where
