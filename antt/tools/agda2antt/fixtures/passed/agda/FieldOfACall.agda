













    f1 : ℕ → ℕ → L
    f2 : ℕ → L
    la : L
    lb : L
    ta : L
    tb : L
    tc : L
  field
  field
  field
  go : ℕ → L
  go : ℕ → L
  go : ℕ → L
  go : ℕ → L
  go : ℕ → ℕ → L
  go w = app (c4 w l .f1 a z) (app (c4 z l .f2 w) (c4 w r .f2 a))
  go w = app (c5 w l .f1 a z) (app (c5 z l .f2 w) (c5 w r .f2 a))
  go x = app (c2 {c} x {b} l .la) (app (c2 {x} a {b} l .lb) (c2 {b} c {x} r .lb))
  go x = app (c3 x a l .tb) (app (c3 a x r .tc) (c3 x x l .tc))
  go x y = app (c1 y x l .la) (app (c1 b y r .la) (app (c1 x b l .lb) (c1 y a r .lb)))
  where
  where
  where
  where
  where
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
c1 : ℕ → ℕ → T → Two
c1 a b (lf v) .lb = cons v (cons a (cons b nil))
c1 a b (node l r) .lb = go (suc a) (suc (suc b))
c1 a b t .la = cons a (cons b (cons a nil))
c1-a : c1 n1 n3 tC .lb ≡ (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) nil)))))))))))))))))))))))))))))))))))))))
c1-a = refl
c1-b : c1 n1 n3 tC .la ≡ (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) nil)))
c1-b = refl
c2 : {a : ℕ} → ℕ → {c : ℕ} → T → Two
c2 {a} b {c} (lf v) .lb = cons v (cons c (cons b (cons a nil)))
c2 {a} b {c} (node l r) .lb = go (suc a)
c2 {a} b {c} t .la = cons a (cons b (cons c nil))
c2-a : c2 {n1} n2 {n4} tC .lb ≡ (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) nil))))))))))))))))))))))))))))))))
c2-a = refl
c3 : ℕ → ℕ → T → Three
c3 a b (lf v) .tc = cons v nil
c3 a b (node l r) .tc = go (suc b)
c3 a b t .ta = cons a (cons b nil)
c3 a b t .tb = app (c3 b a t .ta) (cons (suc a) nil)
c3-a : c3 n1 n3 tC .tc ≡ (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) nil)))))))))))))))))
c3-a = refl
c3-b : c3 n1 n3 tC .tb ≡ (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc zero)) nil)))
c3-b = refl
c4 : ℕ → T → Fn
c4 a (lf v) .f2 z = cons v (cons z (cons a nil))
c4 a (node l r) .f2 z = go (suc z)
c4 a t .f1 = λ x y → cons a (cons x (cons y nil))
c4-a : c4 n1 tC .f2 n3 ≡ (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) nil)))))))))))))))))))))))))))
c4-a = refl
c5 : ℕ → T → Fn
c5 a (lf v) .f2 z = cons v (cons z (cons a nil))
c5 a (node l r) .f2 z = go (suc z)
c5 a t .f1 x y = cons a (cons x (cons y nil))
c5-a : c5 n1 tC .f2 n3 ≡ (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) nil)))))))))))))))))))))))))))
c5-a = refl
module FieldOfACall where
open Fn public
open import Pre
open Three public
open Two public
record Fn : Set where
record Three : Set where
record Two : Set where
