-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module FieldsNested where
open import Pre

record Two : Set where
  field
    la : L
    lb : L
open Two public

record Nest : Set where
  field
    tw : Two
    ex : L
open Nest public

-- more copatterns after .tw
d1 : ℕ → ℕ → T → Nest
d1 a b t .tw .la = cons a (cons b nil)
d1 a b t .tw .lb = cons b (cons a (cons b nil))
d1 a b (lf v) .ex = cons v nil
d1 a b (node l r) .ex = go (suc b)
  where
  go : ℕ → L
  go x = app (d1 x a l .tw .la) (app (d1 b x r .tw .lb) (app (d1 x b l .ex) (d1 a x r .ex)))

d1-a : d1 n1 n3 tC .ex ≡ (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) nil)))))))))))))))))))))))))
