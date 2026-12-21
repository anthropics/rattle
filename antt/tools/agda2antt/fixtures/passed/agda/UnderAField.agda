-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module UnderAField where
open import Pre

-- A λ with a call is handed to a FIELD of something. Agda leaves the record type's parameters out of
-- the field's arguments, so the field's own type does not show the λ's: it is read off the type of
-- what the field is taken of.

record Both (A B : Set) : Set where
  constructor both
  field
    fore : A
    back : B
open Both

Iff : Set → Set → Set
Iff A B = Both (A → B) (B → A)

data W : Set where
  tip : ℕ → W
  sup : (ℕ → ℕ → W) → W

wA : W
wA = sup (λ x y → tip (plus x (plus y y)))

pick : ℕ → ℕ → W
pick zero y = wA
pick (suc x) y = tip (plus (plus x x) y)

wB : W
wB = sup pick

n6 n7 n8 n9 : ℕ
n6 = suc n5
n7 = suc n6
n8 = suc n7
n9 = suc n8

-- the field of a lemma's result, whose type is a name for the record type
lemma : (a b : ℕ) → Iff L ((x y : ℕ) → Tag x → L)
lemma a b = both (λ xs x y t → cons x (cons y (app (untag t) xs)))
                 (λ k → app (k a b (tag a (cons b nil))) (k b (suc a) (tag b nil)))

u1 : W → ℕ → L
u1 (tip v) a = cons v (cons a nil)
u1 (sup h) a = go n2
  where
  go : ℕ → L
  go z = lemma z a .back (λ x y t → app (u1 (h x y) (plus z (plus y y))) (untag t))

u1-a : u1 wA n3 ≡ cons n8 (cons n8 (cons n3 (cons n9 (cons n8 nil))))
u1-a = refl

u1-b : u1 wB n1 ≡ cons n3 (cons n4 (cons n1 (cons n3 (cons n8 nil))))
u1-b = refl

-- a variable of the λ whose type mentions an earlier one goes into the call
retag : {n : ℕ} → Tag n → Tag (suc n)
retag (tag n xs) = tag (suc n) (cons n xs)

u2 : W → (n : ℕ) → Tag n → L
u2 (tip v) n t = cons v (cons n (untag t))
u2 (sup h) n t = go n1
  where
  go : ℕ → L
  go z = lemma n z .back (λ x y s → u2 (h y x) (suc x) (retag s))

u2-a : u2 wA n2 (tag n2 nil) ≡ cons n5 (cons n3 (cons n2 (cons n1 (cons n5 (cons n2 (cons n1 nil))))))
u2-a = refl

u2-b : u2 wB n1 (tag n1 nil) ≡ cons n1 (cons n2 (cons n1 (cons n1 (cons n3 (cons n2 (cons n1 nil))))))
u2-b = refl

-- the parent matches on the place where that variable goes, so the place is not made general and
-- the call is abstracted over s, whose type mentions x
u4 : W → (n : ℕ) → Tag n → L
u4 (tip v) n (tag _ xs) = cons v (cons n xs)
u4 (sup h) n t = go n1
  where
  go : ℕ → L
  go z = lemma n z .back (λ x y s → u4 (h y x) (suc x) (retag s))

u4-a : u4 wA n2 (tag n2 nil) ≡ cons n5 (cons n3 (cons n2 (cons n1 (cons n5 (cons n2 (cons n1 nil))))))
u4-a = refl

u4-b : u4 wB n1 (tag n1 nil) ≡ cons n1 (cons n2 (cons n1 (cons n1 (cons n3 (cons n2 (cons n1 nil))))))
u4-b = refl

-- the record is an argument of the helper, and its type mentions an earlier one
tagged : (m : ℕ) → Iff L (Tag m → ℕ → L)
tagged m = both (λ xs s x → cons x (app (untag s) xs))
                (λ k → app (k (tag m nil) m) (k (tag m (cons m nil)) (suc m)))

u5 : W → (n : ℕ) → Tag n → L
u5 (tip v) n (tag _ xs) = cons v (cons n xs)
u5 (sup h) n t = go n2 (tagged n2) n1
  where
  go : (m : ℕ) → Iff L (Tag m → ℕ → L) → ℕ → L
  go m r z = r .back (λ s x → u5 (h z x) (suc m) (retag s))

u5-a : u5 wA n1 (tag n1 nil) ≡ cons n5 (cons n3 (cons n2 (cons n7 (cons n3 (cons n2 (cons n2 nil))))))
u5-a = refl

u5-b : u5 wB n1 (tag n1 nil) ≡ cons n2 (cons n3 (cons n2 (cons n3 (cons n3 (cons n2 (cons n2 nil))))))
u5-b = refl

-- The helper matches on its first argument, so what it binds from there on are its OWN variables in
-- the sense of src/passed.rs: the calls are abstracted over them too, and the types read off the
-- record's type are stated over them. Two calls, with variables of one type in another order.
record Run (m : ℕ) (F : ℕ → Set) : Set where
  constructor mkRun
  field
    here : F m
    run  : (F (suc m) → F m → ℕ → L) → L
open Run

runs : (m : ℕ) → Run m Tag
runs m = mkRun (tag m (cons m nil))
               (λ k → app (k (tag (suc m) nil) (tag m (cons n1 nil)) m)
                          (k (tag (suc m) (cons n2 nil)) (tag m nil) (suc m)))

u6 : W → (n : ℕ) → Tag n → L
u6 (tip v) n (tag _ xs) = cons v (cons n xs)
u6 (sup h) n t = go n3 n3 (runs n3) n1
  where
  go : ℕ → (m : ℕ) → Run m Tag → ℕ → L
  go zero m r z = nil
  go (suc w) m r z = r .run (λ s1 s0 x → app (u6 (h z x) (suc (suc m)) (retag s1))
