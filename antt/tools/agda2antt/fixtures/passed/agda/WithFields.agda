










  go : ℕ → L
  go : ℕ → ℕ → L
  go s = app (w3 r s x) (w3 l y s)
  go s t = app (w3 l t s) (w3 r s x)
  where
  where
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- two values at once, and a catch-all
... | _ = w5 r b a
... | none | none = w4 r n1 n2
... | none | some y = w4 r b y
... | one u = w2 l u y
... | one u = w2 l u y
... | one x = go x b
... | one x = w1 l x b
... | one x = w2 l x b
... | some x | none = w4 l x a
... | some x | some y = app (w4 l y x) (w4 r x y)
... | three u v w = app (w2 l w x) (app (w2 r y v) (w2 r u a))
... | three u v w = w2 l w x
... | three x y z = app (w1 l z y) (app (w1 r y x) (w1 l x z))
... | three x y z = w3 l z x
... | two u v = app (w2 l v x) (app (w2 r u y) (w2 r z b))
... | two u v = app (w2 l v x) (w2 r u y)
... | two x y = app (w1 l y x) (w1 r x y)
... | two x y = app (w5 l y x) (w5 r x y)
... | two x y = go y
... | two x y with mkTri y x
module WithFields where
open import Pre
w1 (lf v) a b = cons v (cons a (cons b nil))
w1 (node l r) a b with mkTri a b
w1 : T → ℕ → ℕ → L
w1-a : w1 tC zero n1 ≡ (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons zero (cons (suc (suc (suc (suc zero)))) (cons zero (cons (suc (suc (suc zero))) (cons (suc zero) (cons zero (cons (suc (suc (suc (suc zero)))) nil)))))))))))))))
w1-a = refl
w1-b : w1 tC n1 n2 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons zero (cons (suc (suc zero)) (cons zero (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) nil))))))))))))))))))))))))
w1-b = refl
w1-c : w1 tC n3 n1 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons zero (cons (suc (suc zero)) (cons zero (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) nil))))))))))))))))))))))))))))))))))))
w1-c = refl
w2 (lf v) a b = cons v (cons a (cons b nil))
w2 (node l r) a b with mkTri a b
w2 (node l r) a b | three x y z with mkTri n1 z
w2 : T → ℕ → ℕ → L
w2-a : w2 tC zero n1 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons zero (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc zero) nil)))))))))))))))))))))
w2-a = refl
w2-b : w2 tC n1 n2 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons zero (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) nil)))))))))))))))))))))))))))))))))))))))
w2-b = refl
w2-c : w2 tC n3 n1 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc zero) nil)))))))))))))))))))))))))))))))))))))))
w2-c = refl
w2-d : w2 tB n1 zero ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons zero (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc zero))) (cons zero (cons (suc zero) nil)))))))))))))))
w2-d = refl
w3 (lf v) a b = cons v (cons a (cons b nil))
w3 (node l r) a b with mkTri a b
w3 : T → ℕ → ℕ → L
w3-a : w3 tC zero n1 ≡ (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons zero nil)))))))))
w3-a = refl
w3-b : w3 tC n1 n2 ≡ (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) (cons (suc (suc zero)) nil))))))
w3-b = refl
w3-c : w3 tC n3 n1 ≡ (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc zero))) nil)))
w3-c = refl
w4 (lf v) a b = cons v (cons a (cons b nil))
w4 (node l r) a b with pred? a | pred? b
w4 : T → ℕ → ℕ → L
w4-a : w4 tC n2 n4 ≡ (cons (suc zero) (cons zero (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons zero (cons (suc (suc (suc zero))) (cons zero (cons (suc (suc zero)) nil))))))))))))
w4-a = refl
w4-b : w4 tC zero n4 ≡ (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) nil))))))
w4-b = refl
w4-c : w4 tC n2 zero ≡ (cons (suc zero) (cons (suc zero) (cons zero (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons zero nil))))))
w4-c = refl
w4-d : w4 tC zero zero ≡ (cons (suc (suc zero)) (cons (suc zero) (cons zero (cons (suc (suc (suc zero))) (cons zero (cons (suc zero) nil))))))
w4-d = refl
w5 (lf v) a b = cons v (cons a (cons b nil))
w5 (node l r) a b with mkTri a b
w5 : T → ℕ → ℕ → L
w5-a : w5 tC n1 n4 ≡ (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc (suc zero)))) nil))))))
w5-a = refl
w5-b : w5 tC zero n4 ≡ (cons (suc (suc (suc zero))) (cons zero (cons (suc (suc (suc (suc zero)))) nil)))
w5-b = refl
