





    c : (λ (_ : ℕ) → x) ≡ (λ (_ : ℕ) → suc zero)
    d : (λ (y : ℕ) → y) ≡ (λ (w : ℕ) → w)
    e : y ≡ zero
    x : ℕ
    y : ℕ
  field
  field
-- 'x') over a reference to the field x: printed 'λ x. x' it would be the identity, not the
-- a binder that the source itself spells like an earlier field
-- constant function, and antt would admit that record. 'mk' has a 'refl' that fits the right
-- Copyright 2026 Anthropic PBC
-- Inside a record declaration a later field's type refers to an earlier FIELD by its bare name,
-- so a binder there must not print like a field. 'c' has an unnamed λ binder (which would print
-- SPDX-License-Identifier: Apache-2.0
-- type only.
mk : R
mk = record { x = suc zero ; c = refl }
module FieldBinder where
ms : S
ms = record { y = zero ; d = refl ; e = refl }
open import Base
record R : Set where
record S : Set where
