








  ih : {x y : ℕ} → L
  ih : ℕ → ℕ → L
  ih : ℕ → ℕ → L
  ih x y = b1 l y x
  ih x y = b3 l y x
  ih {x} {y} = b4 l {y} {x}
  ih2 : ℕ → ℕ → L
  ih2 y x = b1 r (plus x a) y
  ih′ : ℕ → L
  ih′ = b3 r a
  inner : ℕ → ℕ
  inner x = b2 r (plus x a)
  outer : ℕ → ℕ
  outer y = b2 l (inner (suc y))
  where
  where
  where
  where
-- a name for a call whose argument is a name for a call
-- a name partially applied
-- Copyright 2026 Anthropic PBC
-- helpers that only name a call, with arguments in another order, used twice, under a λ, and in each other
-- hidden arguments of a name for a call
-- SPDX-License-Identifier: Apache-2.0
b1 (lf v) a b = cons v (cons a (cons b nil))
b1 (node l r) a b = app (ih b a) (app (ih a n1) (mapL (λ a → ih2 a b) (cons n4 (cons n5 nil))))
b1 : T → ℕ → ℕ → L
b1-a : b1 tB n2 n3 ≡ (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) nil))))))))))))))))))))))))))))))
b1-a = refl
b2 (lf v) a = plus v (plus a a)
b2 (node l r) a = outer n1
b2 : T → ℕ → ℕ
b2-a : b2 tB n2 ≡ (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
b2-a = refl
b3 (lf v) a b = cons v (cons a (cons b nil))
b3 (node l r) a b = app (mapL (ih a) (cons n4 (cons n5 nil))) (mapL ih′ (cons b nil))
b3 : T → ℕ → ℕ → L
b3-a : b3 tB n2 n3 ≡ (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) nil)))))))))))))))))))))
b3-a = refl
b4 (lf v) {a} {b} = cons v (cons a (cons b nil))
b4 (node l r) {a} {b} = app (ih {b} {a}) (ih {n1} {b})
b4 : T → {a : ℕ} → {b : ℕ} → L
b4-a : b4 tB {n2} {n3} ≡ (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons (suc zero) nil))))))))))))
b4-a = refl
module NamesACall where
open import Pre
