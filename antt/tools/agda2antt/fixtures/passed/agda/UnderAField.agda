
























































                                             (u6 (h x w) (suc m) (retag s0)))
                          (k (tag (suc m) (cons n2 nil)) (tag m nil) (suc m)))
                 (λ k → app (k a b (tag a (cons b nil))) (k b (suc a) (tag b nil)))
                (λ k → app (k (tag m nil) m) (k (tag m (cons m nil)) (suc m)))
               (λ k → app (k (tag (suc m) nil) (tag m (cons n1 nil)) m)
    back : B
    fore : A
    here : F m
    run  : (F (suc m) → F m → ℕ → L) → L
  constructor both
  constructor mkK
  constructor mkRun
  constructor nest
  cont : (Nest ℕ → L) → Cont
  contK : (K ℕ → L) → ContK
  contN : (ℕ → L) → ContN
  field
  field
  field inner : Iff L (A → ℕ → L)
  field runK : (Nest A → L) → L
  go (suc w) m r z = r .run (λ s1 s0 x → app (u6 (h z x) (suc (suc m)) (retag s1))
  go : (m : ℕ) → Iff L (Tag m → ℕ → L) → ℕ → L
  go : ℕ → (m : ℕ) → Run m Tag → ℕ → L
  go : ℕ → L
  go : ℕ → L
  go : ℕ → L
  go : ℕ → L
  go : ℕ → L
  go : ℕ → L
  go : ℕ → L
  go m r z = r .back (λ s x → u5 (h z x) (suc m) (retag s))
  go z = lemma n z .back (λ x y s → u2 (h y x) (suc x) (retag s))
  go z = lemma n z .back (λ x y s → u4 (h y x) (suc x) (retag s))
  go z = lemma z a .back (λ x y t → app (u1 (h x y) (plus z (plus y y))) (untag t))
  go z = mapL (λ m → lemN m .back (λ x → u10 (h z z) x (tag x nil))) (cons z nil)
  go z = runC (cont (λ v → v .inner .back (λ x y → u7 (h z z) x (tag x nil)))) (mkNest z)
  go z = runCK (contK (λ w → w .runK (λ v → v .inner .back (λ x y → u8 (h z z) x (tag x nil))))) (mkK′ z)
  go z = runCN (contN (λ m → lemN m .back (λ x → u9 (h z z) x (tag x nil)))) z
  go zero m r z = nil
  go1 : ℕ → L
  go1 z = deep z .back .back (λ x → u3 (h x z) (plus x a))
  go2 : Iff L (ℕ → L) → ℕ → L
  go2 r z = r .back (λ x → u3 (h z x) (plus x x))
  sup : (ℕ → ℕ → W) → W
  tip : ℕ → W
  where
  where
  where
  where
  where
  where
  where
  where
  where
  where
-- a field of a field, and the record is an argument of the helper
-- a variable of the λ whose type mentions an earlier one goes into the call
-- A λ with a call is handed to a FIELD of something. Agda leaves the record type's parameters out of
-- and runK's own type gives v : Nest _.
-- argument of the call and gets the type that the function declares for that argument. What could be
-- cannot be read off, and inner's own type gives v .inner : Iff L (_ → ℕ → L).
-- Copyright 2026 Anthropic PBC
-- In u7 to u10 the group comes out whole WITHOUT reading anything off, because x is itself an
-- is the variable of a λ under a constructor and has no type, so K's parameter cannot be read off,
-- lacks: m is the variable of a λ under a constructor.
-- read off is poorer, and such a group is left as it was.
-- record's type are stated over them. Two calls, with variables of one type in another order.
-- SPDX-License-Identifier: Apache-2.0
-- the call is abstracted over s, whose type mentions x
-- the field of a lemma's result, whose type is a name for the record type
-- the field's arguments, so the field's own type does not show the λ's: it is read off the type of
-- The helper matches on its first argument, so what it binds from there on are its OWN variables in
-- the parent matches on the place where that variable goes, so the place is not made general and
-- the record is an argument of the helper, and its type mentions an earlier one
-- the sense of src/passed.rs: the calls are abstracted over them too, and the types read off the
-- u10: the same with m typed. Reading off would serve too, and would abstract the call over m as well.
-- u7: v is the variable of a λ that is a constructor's argument and has no type, so Nest's parameter
-- u8: the type of what the field is taken of IS at hand and holds a parameter that Agda left out: w
-- u9: the type read off, x : KN m, mentions a variable that has no type itself and that the call
-- what the field is taken of.
data Cont : Set where
data ContK : Set where
data ContN : Set where
data W : Set where
deep : (a : ℕ) → Both ℕ (Iff L (ℕ → L))
deep a = both a (both (λ xs x → cons x xs) (λ k → app (k a) (k (suc a))))
Iff : Set → Set → Set
Iff A B = Both (A → B) (B → A)
KN : ℕ → Set
KN _ = ℕ
lemma : (a b : ℕ) → Iff L ((x y : ℕ) → Tag x → L)
lemma a b = both (λ xs x y t → cons x (cons y (app (untag t) xs)))
lemN : (m : ℕ) → Both ℕ ((KN m → L) → L)
lemN m = both m (λ k → app (k m) (k (suc m)))
mkK′ : (z : ℕ) → K ℕ
mkK′ z = mkK (λ k → k (mkNest z))
mkNest : (z : ℕ) → Nest ℕ
mkNest z = nest (both (λ xs x y → xs) (λ k → app (k z n1) (k n4 z)))
module UnderAField where
n6 = suc n5
n6 n7 n8 n9 : ℕ
n7 = suc n6
n8 = suc n7
n9 = suc n8
open Both
open import Pre
open K
open Nest
open Run
pick (suc x) y = tip (plus (plus x x) y)
pick : ℕ → ℕ → W
pick zero y = wA
record Both (A B : Set) : Set where
record K (A : Set) : Set where
record Nest (A : Set) : Set where
record Run (m : ℕ) (F : ℕ → Set) : Set where
retag (tag n xs) = tag (suc n) (cons n xs)
retag : {n : ℕ} → Tag n → Tag (suc n)
runC (cont k) v = k v
runC : Cont → Nest ℕ → L
runCK (contK k) v = k v
runCK : ContK → K ℕ → L
runCN (contN k) v = k v
runCN : ContN → ℕ → L
runs : (m : ℕ) → Run m Tag
runs m = mkRun (tag m (cons m nil))
tagged : (m : ℕ) → Iff L (Tag m → ℕ → L)
tagged m = both (λ xs s x → cons x (app (untag s) xs))
u1 (sup h) a = go n2
u1 (tip v) a = cons v (cons a nil)
u1 : W → ℕ → L
u1-a : u1 wA n3 ≡ cons n8 (cons n8 (cons n3 (cons n9 (cons n8 nil))))
u1-a = refl
u1-b : u1 wB n1 ≡ cons n3 (cons n4 (cons n1 (cons n3 (cons n8 nil))))
u1-b = refl
u10 (sup h) n t = go n2
u10 (tip v) n t = cons v (cons n (untag t))
u10 : W → (n : ℕ) → Tag n → L
u10-a : u10 wA n2 (tag n2 nil) ≡ cons n6 (cons n2 (cons n6 (cons n3 nil)))
u10-a = refl
u10-b : u10 wB n1 (tag n1 nil) ≡ cons n4 (cons n2 (cons n4 (cons n3 nil)))
u10-b = refl
u2 (sup h) n t = go n1
u2 (tip v) n t = cons v (cons n (untag t))
u2 : W → (n : ℕ) → Tag n → L
u2-a : u2 wA n2 (tag n2 nil) ≡ cons n5 (cons n3 (cons n2 (cons n1 (cons n5 (cons n2 (cons n1 nil))))))
u2-a = refl
u2-b : u2 wB n1 (tag n1 nil) ≡ cons n1 (cons n2 (cons n1 (cons n1 (cons n3 (cons n2 (cons n1 nil))))))
u2-b = refl
u3 (sup h) a = app (go1 n1) (go2 (deep n2 .back) n3)
u3 (tip v) a = cons v (cons a nil)
u3 : W → ℕ → L
u3-a : u3 wA n1 ≡ cons n3 (cons n2 (cons n4 (cons n3 (cons n7 (cons n4 (cons n9 (cons n6 nil)))))))
u3-a = refl
u3-b : u3 wB n2 ≡ cons n1 (cons n3 (cons n3 (cons n4 (cons n6 (cons n4 (cons n7 (cons n6 nil)))))))
u3-b = refl
u4 (sup h) n t = go n1
u4 (tip v) n (tag _ xs) = cons v (cons n xs)
u4 : W → (n : ℕ) → Tag n → L
u4-a : u4 wA n2 (tag n2 nil) ≡ cons n5 (cons n3 (cons n2 (cons n1 (cons n5 (cons n2 (cons n1 nil))))))
u4-a = refl
u4-b : u4 wB n1 (tag n1 nil) ≡ cons n1 (cons n2 (cons n1 (cons n1 (cons n3 (cons n2 (cons n1 nil))))))
u4-b = refl
u5 (sup h) n t = go n2 (tagged n2) n1
u5 (tip v) n (tag _ xs) = cons v (cons n xs)
u5 : W → (n : ℕ) → Tag n → L
u5-a : u5 wA n1 (tag n1 nil) ≡ cons n5 (cons n3 (cons n2 (cons n7 (cons n3 (cons n2 (cons n2 nil))))))
u5-a = refl
u5-b : u5 wB n1 (tag n1 nil) ≡ cons n2 (cons n3 (cons n2 (cons n3 (cons n3 (cons n2 (cons n2 nil))))))
u5-b = refl
u6 (sup h) n t = go n3 n3 (runs n3) n1
u6 (tip v) n (tag _ xs) = cons v (cons n xs)
u6 : W → (n : ℕ) → Tag n → L
u6-a : u6 wA n2 (tag n2 nil) ≡ cons n7 (cons n5 (cons n4 (cons n7 (cons n4 (cons n3 (cons n1 (cons n9 (cons n5 (cons n4 (cons n2 (cons n8 (cons n4 (cons n3 nil)))))))))))))
u6-a = refl
u6-b : u6 wB n1 (tag n1 nil) ≡ cons n3 (cons n5 (cons n4 (cons n6 (cons n4 (cons n3 (cons n1 (cons n4 (cons n5 (cons n4 (cons n2 (cons n8 (cons n4 (cons n3 nil)))))))))))))
u6-b = refl
u7 (sup h) n t = go n2
u7 (tip v) n t = cons v (cons n (untag t))
u7 : W → (n : ℕ) → Tag n → L
u7-a : u7 wA n2 (tag n2 nil) ≡ cons n6 (cons n2 (cons n6 (cons n4 nil)))
u7-a = refl
u7-b : u7 wB n1 (tag n1 nil) ≡ cons n4 (cons n2 (cons n4 (cons n4 nil)))
u7-b = refl
u8 (sup h) n t = go n2
u8 (tip v) n t = cons v (cons n (untag t))
u8 : W → (n : ℕ) → Tag n → L
u8-a : u8 wA n2 (tag n2 nil) ≡ cons n6 (cons n2 (cons n6 (cons n4 nil)))
u8-a = refl
u8-b : u8 wB n1 (tag n1 nil) ≡ cons n4 (cons n2 (cons n4 (cons n4 nil)))
u8-b = refl
u9 (sup h) n t = go n2
u9 (tip v) n t = cons v (cons n (untag t))
u9 : W → (n : ℕ) → Tag n → L
u9-a : u9 wA n2 (tag n2 nil) ≡ cons n6 (cons n2 (cons n6 (cons n3 nil)))
u9-a = refl
u9-b : u9 wB n1 (tag n1 nil) ≡ cons n4 (cons n2 (cons n4 (cons n3 nil)))
u9-b = refl
wA : W
wA = sup (λ x y → tip (plus x (plus y y)))
wB : W
wB = sup pick
