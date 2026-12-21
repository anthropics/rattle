-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module WithFields where
open import Pre

w1 : T → ℕ → ℕ → L
w1 (lf v) a b = cons v (cons a (cons b nil))
w1 (node l r) a b with mkTri a b
... | one x = w1 l x b
... | two x y = app (w1 l y x) (w1 r x y)
... | three x y z = app (w1 l z y) (app (w1 r y x) (w1 l x z))

w1-a : w1 tC zero n1 ≡ (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons zero (cons (suc (suc (suc (suc zero)))) (cons zero (cons (suc (suc (suc zero))) (cons (suc zero) (cons zero (cons (suc (suc (suc (suc zero)))) nil)))))))))))))))
w1-a = refl
w1-b : w1 tC n1 n2 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons zero (cons (suc (suc zero)) (cons zero (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) nil))))))))))))))))))))))))
w1-b = refl
w1-c : w1 tC n3 n1 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons zero (cons (suc (suc zero)) (cons zero (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) nil))))))))))))))))))))))))))))))))))))
w1-c = refl

w2 : T → ℕ → ℕ → L
w2 (lf v) a b = cons v (cons a (cons b nil))
w2 (node l r) a b with mkTri a b
... | one x = w2 l x b
... | two x y with mkTri y x
... | one u = w2 l u y
... | two u v = app (w2 l v x) (w2 r u y)
... | three u v w = app (w2 l w x) (app (w2 r y v) (w2 r u a))
w2 (node l r) a b | three x y z with mkTri n1 z
... | one u = w2 l u y
... | two u v = app (w2 l v x) (app (w2 r u y) (w2 r z b))
... | three u v w = w2 l w x

w2-a : w2 tC zero n1 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons zero (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc zero) nil)))))))))))))))))))))
w2-a = refl
w2-b : w2 tC n1 n2 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons zero (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) nil)))))))))))))))))))))))))))))))))))))))
w2-b = refl
w2-c : w2 tC n3 n1 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc zero) nil)))))))))))))))))))))))))))))))))))))))
w2-c = refl
w2-d : w2 tB n1 zero ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons zero (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc zero))) (cons zero (cons (suc zero) nil)))))))))))))))
w2-d = refl

w3 : T → ℕ → ℕ → L
w3 (lf v) a b = cons v (cons a (cons b nil))
w3 (node l r) a b with mkTri a b
