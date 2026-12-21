-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module ThreeDeep where
open import Pre

h1 : T → ℕ → L
h1 (lf v) a = cons v (cons a nil)
h1 (node l r) a = g1 (suc a) a
  where
  g1 : ℕ → ℕ → L
  g1 x y = app (h1 l x) (g2 y x)
    where
    g2 : ℕ → ℕ → L
    g2 u w = app (h1 r (plus u y)) (g3 w u)
      where
      g3 : ℕ → ℕ → L
      g3 s zero = h1 l (plus s x)
      g3 s (suc t) = app (h1 r t) (h1 l (plus w s))

h1-a : h1 tC n2 ≡ (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons zero (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))
h1-a = refl
h1-b : h1 tB zero ≡ (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons zero (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons zero (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) nil))))))))))))))))))
h1-b = refl

-- as h1, and the parent matches on its second argument, so nothing is general
h2 : T → ℕ → ℕ → L
h2 (lf v) zero b = cons v (cons b nil)
h2 (lf v) (suc a) b = cons v (cons a (cons b nil))
h2 (node l r) a b = g1 (suc b) b
  where
  g1 : ℕ → ℕ → L
  g1 x y = app (h2 l a x) (g2 y x)
