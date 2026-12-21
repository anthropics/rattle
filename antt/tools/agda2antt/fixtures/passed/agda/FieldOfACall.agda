-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module FieldOfACall where
open import Pre

record Two : Set where
  field
    la : L
    lb : L
open Two public

c1 : ℕ → ℕ → T → Two
c1 a b t .la = cons a (cons b (cons a nil))
c1 a b (lf v) .lb = cons v (cons a (cons b nil))
c1 a b (node l r) .lb = go (suc a) (suc (suc b))
  where
  go : ℕ → ℕ → L
  go x y = app (c1 y x l .la) (app (c1 b y r .la) (app (c1 x b l .lb) (c1 y a r .lb)))

c1-a : c1 n1 n3 tC .lb ≡ (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) nil)))))))))))))))))))))))))))))))))))))))
c1-a = refl
c1-b : c1 n1 n3 tC .la ≡ (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) nil)))
c1-b = refl

c2 : {a : ℕ} → ℕ → {c : ℕ} → T → Two
c2 {a} b {c} t .la = cons a (cons b (cons c nil))
c2 {a} b {c} (lf v) .lb = cons v (cons c (cons b (cons a nil)))
c2 {a} b {c} (node l r) .lb = go (suc a)
  where
  go : ℕ → L
  go x = app (c2 {c} x {b} l .la) (app (c2 {x} a {b} l .lb) (c2 {b} c {x} r .lb))

c2-a : c2 {n1} n2 {n4} tC .lb ≡ (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) nil))))))))))))))))))))))))))))))))
c2-a = refl

record Three : Set where
  field
    ta : L
    tb : L
    tc : L
open Three public
