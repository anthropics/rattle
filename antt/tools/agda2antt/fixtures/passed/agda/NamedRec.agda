-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module NamedRec where
open import Pre

-- a top-level function called 'rec', of the very type of the argument that is passed in
rec : ℕ → L
rec x = cons x (cons x (cons x nil))

a1 : T → ℕ → L
a1 (lf v) a = cons v (cons a nil)
a1 (node l r) a = go (suc a) a
  where
  go : ℕ → ℕ → L
  go x zero = app (rec x) (a1 l x)
  go x (suc y) = app (a1 l y) (rec y)

a1-a : a1 tB n2 ≡ (cons (suc zero) (cons zero (cons zero (cons zero (cons zero (cons (suc zero) (cons (suc zero) (cons (suc zero) nil))))))))
a1-a = refl
a1-b : a1 tB zero ≡ (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons zero (cons zero (cons zero (cons zero nil))))))))
a1-b = refl

rec1 rec2 : ℕ → L
rec1 x = cons x nil
rec2 x = cons x (cons x nil)

a2 : T → ℕ → L
a2 (lf v) a = cons v (cons a nil)
a2 (node l r) a = go (suc a) a
  where
  go : ℕ → ℕ → L
  go x zero = app (rec2 x) (app (a2 l x) (a2 r x))
  go x (suc y) = app (a2 r y) (app (rec1 y) (a2 l x))

a2-a : a2 tB n2 ≡ (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) nil))))))))
a2-a = refl
a2-b : a2 tB zero ≡ (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons zero (cons zero (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) nil)))))))))
a2-b = refl

-- a top-level value called 'e', of the matched type
e : Tri
e = two n4 n5

