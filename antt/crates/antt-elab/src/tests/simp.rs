// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `simp L t` and `simp L at h` (spec §4.13), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, Status, check_file, check_file_with};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// (status, first error kind, first error message) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

const PROGRAMS: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

abbrev +-suc : (n k : ℕ) → n + suc k ≡ suc (n + k)
+-suc zero k = refl
+-suc (suc n) k = ap suc (+-suc n k)

-- one lemma, one place
abbrev s1 : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
s1 f k = simp +-zero refl

-- two differing instances in one round
abbrev s2 : (f : ℕ → ℕ → ℕ) (a b : ℕ) → f (a + zero) (b + zero) ≡ f a b
s2 f a b = simp +-zero refl

-- two lemmas, several rounds, whatever the order listed
abbrev s3 : (f : ℕ → ℕ) (k n : ℕ) → f (k + suc (n + zero)) ≡ f (suc (k + n))
s3 f k n = simp (+-suc, +-zero) refl

abbrev s4 : (f : ℕ → ℕ) (k : ℕ) → f (k + suc (suc (suc zero))) ≡ f (suc (suc (suc k)))
s4 f k = simp (+-zero, +-suc) refl

-- under a binder: the instance names the bound variable
abbrev s5 : (F : (ℕ → ℕ) → ℕ) → F (λ n. n + zero) ≡ F (λ n. n)
s5 F = simp +-zero refl

abbrev s6 : (P : (ℕ → ℕ) → Type 0) → P (λ n. n) → P (λ n. n + zero)
s6 P h = simp +-zero h

abbrev s7 : (Q : ℕ → Type 0) → ((n : ℕ) → Q n) → (n : ℕ) → Q (n + zero)
s7 Q h = simp +-zero h

-- a hypothesis
abbrev s8 : (P : ℕ → Type 0) (k : ℕ) → P (k + suc zero) → P (suc k)
s8 P k h = simp (+-zero, +-suc) at h

-- the other way
abbrev s9 : (f : ℕ → ℕ) (k n : ℕ) → f (suc (k + n)) ≡ f (k + suc n)
s9 f k n = simp (← +-suc) refl

-- a local equation
abbrev s10 : (f : ℕ → ℕ) (a b : ℕ) → a ≡ b → f a ≡ f b
s10 f a b e = simp e refl

abbrev s11 : (g : ℕ → ℕ) (f : ℕ → ℕ) (e : (x : ℕ) → g x ≡ x) (a : ℕ) → f (g (g a)) ≡ f a
s11 g f e a = simp e refl

-- a polymorphic lemma
abbrev id' {ℓ} : {A : Type ℓ} → A → A
id' x = x

abbrev wrap {ℓ} : {A : Type ℓ} → A → A
wrap x = id' x

data Box {ℓ} (A : Type ℓ) : Type ℓ where
  box : A → Box A

abbrev unbox {ℓ} : {A : Type ℓ} → Box A → A
unbox (box a) = a

abbrev rebox {ℓ} : {A : Type ℓ} (b : Box A) → box (unbox b) ≡ b
rebox (box a) = refl

abbrev s12 : (f : Box ℕ → ℕ) (b : Box ℕ) → f (box (unbox b)) ≡ f b
s12 f b = simp rebox refl

-- a law record
record IsComm (A : Type 0) (op : A → A → A) : Type 0 where
  unit : A
  unit-l : (a : A) → op unit a ≡ a

abbrev op-unit : (A : Type 0) (op : A → A → A) (L : IsComm A op) (a : A) → op L.unit a ≡ a
op-unit A op L a = L.unit-l a

abbrev s13 : (A : Type 0) (op : A → A → A) (L : IsComm A op) (f : A → A) (x : A) → f (op L.unit (op L.unit x)) ≡ f x
s13 A op L f x = simp (op-unit, L) refl

-- a side condition from the list
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev s14 : (f g : ℕ → ℕ) (Pos : ℕ → Type 0) (e : (n : ℕ) → Pos n → g n ≡ n) (k : ℕ) → Pos k → f (g k) ≡ f k
s14 f g Pos e k p = simp (e, p) refl

-- nothing applies; and a loop
abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm zero n = rw +-zero refl
+-comm (suc k) n = rw (+-suc, +-comm k n) refl

abbrev bad1 : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k
bad1 f k = simp +-zero refl

-- commutativity is applied only where it makes the term smaller, so it ends, and both sides meet
abbrev s15 : (f : ℕ → ℕ) (a b : ℕ) → f (a + b) ≡ f (b + a)
s15 f a b = simp +-comm refl

abbrev +-assoc : (a b c : ℕ) → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = ap suc (+-assoc a b c)

abbrev +-left-comm : (a b c : ℕ) → a + (b + c) ≡ b + (a + c)
+-left-comm a b c = rw (← +-assoc, +-comm a b, +-assoc) refl

abbrev s16 : (f : ℕ → ℕ) (a b c : ℕ) → f ((c + a) + b) ≡ f (b + (a + c))
s16 f a b c = simp (+-assoc, +-comm, +-left-comm) refl

-- a side condition that holds by computation, and one that simp proves by the same rules
abbrev s17 : (f g : ℕ → ℕ) (e : (n : ℕ) → zero + n ≡ n → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
s17 f g e k = simp e refl

abbrev s18 : (f g : ℕ → ℕ) (e : (n : ℕ) → n + zero ≡ n → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
s18 f g e k = simp (e, +-zero) refl

-- an equation that unfolds a definition is applied once, and not again to what it has left
abbrev dbl : ℕ → ℕ
dbl n = n + n

abbrev dbl-def : (n : ℕ) → dbl n ≡ n + n
dbl-def n = refl

abbrev s19 : (P : ℕ → Type 0) (k : ℕ) → P (k + k) → P (dbl k)
s19 P k h = simp dbl-def h

abbrev bad2 : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f (k + zero)
bad2 f k = simp (← +-zero) refl

-- `v`'s type depends on the first `n + zero`, so that place is left alone, and the other is rewritten
abbrev s20 : (W : ℕ → Type 0) (P : (m : ℕ) → W m → ℕ → Type 0) (n : ℕ) (v : W (n + zero)) → P (n + zero) v n → P (n + zero) v (n + zero)
s20 W P n v h = simp +-zero h

-- two places that depend on one another are rewritten together
abbrev s21 : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (Q : (m : ℕ) → W m → Type 0) (n : ℕ) → Q n (g n) → Q (n + zero) (g (n + zero))
s21 W g Q n h = simp +-zero h

-- five summands are sorted, in many rounds
abbrev s22 : (f : ℕ → ℕ) (a b c d e : ℕ) → f ((((e + d) + c) + b) + a) ≡ f (a + (b + (c + (d + e))))
s22 f a b c d e = simp (+-assoc, +-comm, +-left-comm) refl

-- a law lemma at its own level: the listed record shows the level
record IsUnit {ℓ} (A : Type ℓ) (op : A → A → A) : Type ℓ where
  unit : A
  unit-l : (a : A) → op unit a ≡ a

abbrev op-unit' {ℓ} : (A : Type ℓ) (op : A → A → A) (L : IsUnit A op) (a : A) → op L.unit a ≡ a
op-unit' A op L a = L.unit-l a

abbrev s23 : (A : Type 0) (op : A → A → A) (L : IsUnit A op) (f : A → A) (x : A) → f (op L.unit x) ≡ f x
s23 A op L f x = simp (op-unit', L) refl

-- a `where`-bound function is named in the list as in `rw`'s
abbrev s24 : (f : ℕ → ℕ) (k : ℕ) → ℕ
s24 f k = let h : f (go k) ≡ f k = simp (+-zero, go) refl in zero
  where
    go : ℕ → ℕ
    go n = n + zero

-- a place that is left alone does not keep the position around it from being rewritten, whatever the order listed
abbrev s25 : (W : ℕ → Type 0) (h : (m : ℕ) → W m → ℕ) (hz : (m : ℕ) (w : W m) → h m w ≡ zero) (n : ℕ) (v : W (n + zero)) → h (n + zero) v ≡ zero
s25 W h hz n v = simp (+-zero, hz) refl

abbrev s26 : (W : ℕ → Type 0) (h : (m : ℕ) → W m → ℕ) (hz : (m : ℕ) (w : W m) → h m w ≡ zero) (n : ℕ) (v : W (n + zero)) → h (n + zero) v ≡ zero
s26 W h hz n v = simp (hz, +-zero) refl

-- two places that go together, beside one that must be left alone
abbrev s27 : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (Q : (m : ℕ) → W m → Type 0) (P : (m : ℕ) → W m → Type 0) (n : ℕ) (v : W (n + zero)) → (P (n + zero) v → Q n (g n)) → P (n + zero) v → Q (n + zero) (g (n + zero))
s27 W g Q P n v h = simp +-zero h

-- the order tells fields and constructors apart
record Pair : Type 0 where
  fst : ℕ
  snd : ℕ

abbrev s28 : (f : ℕ → ℕ) (p : Pair) → f (p.fst + p.snd) ≡ f (p.snd + p.fst)
s28 f p = simp +-comm refl

data D : Type 0 where
  d1 : ℕ → D
  d2 : ℕ → D

abbrev s29 : (op : D → D → D) (comm : (x y : D) → op x y ≡ op y x) (f : D → ℕ) (a : ℕ) → f (op (d1 a) (d2 a)) ≡ f (op (d2 a) (d1 a))
s29 op comm f a = simp comm refl

abbrev s30 : (f : ℕ → ℕ) (p : Pair) (c : ℕ) → f ((p.fst + c) + p.snd) ≡ f (p.snd + (c + p.fst))
s30 f p c = simp (+-assoc, +-comm, +-left-comm) refl

-- `+-suc` is applied only on the way to no proof of `e`'s side condition, so it counts as never applied
abbrev s31 : (f g : ℕ → ℕ) (e : (n : ℕ) → n + suc zero ≡ suc zero → g n ≡ n) (k : ℕ) → f (g k) ≡ f (g (k + zero))
s31 f g e k = simp (e, +-suc, +-zero) refl

-- one value that stands at two places, of which one must be left alone: first the first, then the second
abbrev D1 : (W : ℕ → Type 0) (P : (m : ℕ) → W m → ℕ → Type 0) (x : ℕ) → W x → Type 0
D1 W P x v = P x v x

abbrev s32 : (W : ℕ → Type 0) (P : (m : ℕ) → W m → ℕ → Type 0) (n : ℕ) (v : W (n + zero)) → P (n + zero) v n → D1 W P (n + zero) v
s32 W P n v h = simp +-zero h

abbrev D2 : (W : ℕ → Type 0) (Q : ℕ → (m : ℕ) → W m → Type 0) (x : ℕ) → W x → Type 0
D2 W Q x v = Q x x v

abbrev s33 : (W : ℕ → Type 0) (Q : ℕ → (m : ℕ) → W m → Type 0) (n : ℕ) (v : W (n + zero)) → Q n (n + zero) v → D2 W Q (n + zero) v
s33 W Q n v h = simp +-zero h

-- two places whose ways read alike in words (two implicits named `n`) are two places
abbrev pk : (W Q : ℕ → Type 0) (s : ℕ) {n : ℕ} → W n → {n : ℕ} → Q n → Type 0
pk W Q zero v q = W zero
pk W Q (suc s) v q = W zero

abbrev s34 : (W Q : ℕ → Type 0) (g : (m : ℕ) → Q m) (F : Type 0 → Type 0) (s a b : ℕ) (v : W (a + zero)) (h : F (pk W Q s {n = a + zero} v {n = b} (g b))) → F (pk W Q s {n = a + zero} v {n = b + zero} (g (b + zero)))
s34 W Q g F s a b v h = simp +-zero h

-- a path between functions: the λs are the path's ends
abbrev s36 : (k : ℕ) → ◌≡◌ {A = ℕ → ℕ} (λ n. n + zero) (λ n. n)
s36 k = simp +-zero refl

-- the order tells level arguments apart
abbrev cst {ℓ} : ℕ → ℕ
cst zero = zero
cst (suc n) = zero

abbrev s35 : (f : ℕ → ℕ) (a : ℕ) → f (cst {0} a + cst {1} a) ≡ f (cst {1} a + cst {0} a)
s35 f a = simp +-comm refl

-- a hypothesis of function type fills a side condition, though its own type ends in a path
abbrev s37 : (f g : ℕ → ℕ) (e : ((a b : ℕ) → f a ≡ f b → a ≡ b) → (n : ℕ) → g n ≡ n) (hf : (a b : ℕ) → f a ≡ f b → a ≡ b) (k : ℕ) → f (g k) ≡ f k
s37 f g e hf k = simp (e, hf) refl

-- and so does a function whose type ends in no path
abbrev s38 : (f g : ℕ → ℕ) (e : (d : ℕ → ℕ → ℕ) (n : ℕ) → g n ≡ n) (d : ℕ → ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
s38 f g e d k = simp (e, d) refl

-- an entry that is no equation and fills nothing is told
abbrev s39 : (f : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (x : (n : ℕ) → n ≡ f n) (k : ℕ) → f (k + zero) ≡ f k
s39 f d x k = simp (+-zero, d, x) refl

-- a λ and a variable are not taken for one another: the equation is no permutation, and is applied
abbrev s40 : (F : (ℕ → ℕ) → ℕ → ℕ) (h : ℕ → ℕ) (e : (n : ℕ) → F h n ≡ F (λ x. zero) n) (k : ℕ) → F h k ≡ F (λ x. zero) k
s40 F h e k = simp e refl

-- a lemma's bare name fills a side condition too, if it has no level of its own to be found
abbrev suc-inj : (a b : ℕ) → suc a ≡ suc b → a ≡ b
suc-inj a b p = λ i. pred (p i)
  where
    pred : ℕ → ℕ
    pred zero = zero
    pred (suc n) = n

abbrev s41 : (f g : ℕ → ℕ) (e : ((a b : ℕ) → suc a ≡ suc b → a ≡ b) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
s41 f g e k = simp (e, suc-inj) refl

-- a given that was tried for an instance that is not put has filled nothing
abbrev s42 : (f g : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (e : (c : ℕ → ℕ → ℕ) (p : zero ≡ suc zero) (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k + zero) ≡ f (g k)
s42 f g d e k = simp (+-zero, e, d) refl

-- nor has one that filled an argument only on the way to no proof of a side condition
abbrev s43 : (f h g : ℕ → ℕ) (D : Type 0) (d : D) (eg : D → g zero ≡ suc zero) (e : g zero ≡ zero → (n : ℕ) → h n ≡ n) (k : ℕ) → f (h k + zero) ≡ f (h k)
s43 f h g D d eg e k = simp (e, eg, +-zero, d) refl

-- nor one that filled an argument in the proof of a side condition of an instance that is then not put
abbrev s44 : (f h g : ℕ → ℕ) (D Q0 : Type 0) (d : D) (eg : D → g zero ≡ zero) (e : g zero ≡ zero → Q0 → (n : ℕ) → h n ≡ n) (k : ℕ) → f (h k + zero) ≡ f (h k)
s44 f h g D Q0 d eg e k = simp (e, eg, +-zero, d) refl

-- under the face `i = 0`, which the walk enters, the side `p i` is `a`: the place `a` there is an instance, and so is `p i`
abbrev s45 : (a c : ℕ) (p : a ≡ c) (G : (i : 𝕀) → ([ i = 0 ] → ℕ) → ℕ) (i : 𝕀) (h : p i ≡ c) → G i ([ i = 0 ↦ a ]) ≡ G i ([ i = 0 ↦ c ])
s45 a c p G i h = simp h refl

abbrev s46 : (a c : ℕ) (p : a ≡ c) (G : (i : 𝕀) → ([ i = 0 ] → ℕ) → ℕ) (i : 𝕀) (h : p i ≡ c) → G i ([ i = 0 ↦ p i ]) ≡ G i ([ i = 0 ↦ c ])
s46 a c p G i h = simp h refl

-- the same with an equation applied to the dimension; in the tubes of an `hcom`; and under a cofibration variable, where a
-- variable of a subtype is what the subtype says
abbrev s47 : (A : Type 0) (x y c : A) (p : x ≡ y) (e : (i : 𝕀) → p i ≡ c) (i : 𝕀) (P' : ([ i = 0 ] → A) → Type 0) → P' ([ i = 0 ↦ c ]) → P' ([ i = 0 ↦ x ])
s47 A x y c p e i P' t = simp (e i) t

abbrev s48 : (y y' : ℕ) (p : y ≡ y') (g : ℕ → ℕ) (Q : ℕ → Type 0) (d : ℕ) → ((i : 𝕀) → p i ≡ d) → ((i : 𝕀) → Q (hcom 0 1 (g d) [ i = 0 ↦ j. g d | i = 1 ↦ j. g d ])) → (i : 𝕀) → Q (hcom 0 1 (g (p i)) [ i = 0 ↦ j. g y | i = 1 ↦ j. g y' ])
s48 y y' p g Q d e t = λ i. simp (e i) (t i)

abbrev s49 : (φ : 𝔽) (A : Type 0) (u : [ φ ] → A) (s : A [ φ ↦ u ]) (c : A) (P' : ([ φ ] → A) → Type 0) → ◌≡◌ {A = A} s c → P' ([ φ ↦ c ]) → P' u
s49 φ A u s c P' e t = simp e t

-- a side condition met under the face: the nested round proves `k d ≡ x` only if it finds `q i`'s side `p i` as `x` there
abbrev s50 : (x y c d : ℕ) (p : x ≡ y) (q : (i : 𝕀) → p i ≡ c) (k g : ℕ → ℕ) (e : (n : ℕ) → k n ≡ x → g n ≡ n) (kd : k d ≡ c) (i : 𝕀) (P' : ([ i = 0 ] → ℕ) → Type 0) → P' ([ i = 0 ↦ d ]) → P' ([ i = 0 ↦ g d ])
s50 x y c d p q k g e kd i P' t = simp (e, q i, kd) t

-- a side condition whose path's TYPE mentions `x`: in the nested round the `x` of `F x` stands under no face of that round's
-- walk, only under the outer `i = 0`, where `q i`'s side `p i` is `x`
abbrev s51 : (x y c d : ℕ) (p : x ≡ y) (q : (i : 𝕀) → p i ≡ c) (F : ℕ → Type 0) (g h : (n : ℕ) → F n) (gh : ◌≡◌ {A = F c} (g c) (h c)) (k : ℕ → ℕ) (e : (n : ℕ) → ◌≡◌ {A = F x} (g x) (h x) → k n ≡ n) (i : 𝕀) (P' : ([ i = 0 ] → ℕ) → Type 0) → P' ([ i = 0 ↦ d ]) → P' ([ i = 0 ↦ k d ])
s51 x y c d p q F g h gh k e i P' t = simp (e, q i, gh) t

-- a pretype; a path over a line of types that varies
abbrev bad4 : (P : ℕ → Type 0) (k : ℕ) (h : (φ : 𝔽) → P (k + zero)) → (φ : 𝔽) → P k
bad4 P k h = simp +-zero at h

abbrev bad5 : (B : 𝕀 → Type 0) (x : B 0) (y : B 1) (p : (i : 𝕀) → B i [ i = 0 ↦ x | i = 1 ↦ y ]) (g : B 0 → ℕ) (h : ℕ → ℕ) → h (g x) ≡ h (g x)
bad5 B x y p g h = simp p refl

-- the same of a top-level lemma, whose line of types is its own argument
abbrev over : (B : 𝕀 → Type 0) (x : B 0) → (i : 𝕀) → B i [ i = 0 ↦ x | i = 1 ↦ coe 0 1 (j. B j) x ]
over B x = λ i. coe 0 i (j. B j) x

abbrev bad9 : (h : ℕ → ℕ) (k : ℕ) → h k ≡ h k
bad9 h k = simp over refl

-- a goal that is not yet determined
abbrev bad8 : (f : ℕ → ℕ) (k : ℕ) → ℕ
bad8 f k = let x : f (k + zero) ≡ _ = simp +-zero refl in zero

-- an equation that looks fitting and cannot be applied: a side condition that nothing proves; a level that nothing shows
abbrev bad6 : (f g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ zero → g n ≡ n) (a : ℕ) → f (g a) ≡ f a
bad6 f g h e a = simp e refl

abbrev phantom {ℓ} : (n : ℕ) → n + zero ≡ n
phantom n = +-zero n

abbrev bad7 : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
bad7 f k = simp phantom refl

-- no place but one that must be left alone
abbrev bad3 : (W : ℕ → Type 0) (P : (m : ℕ) → W m → Type 0) (n : ℕ) (v : W (n + zero)) → P (n + zero) v → P (n + zero) v
bad3 W P n v h = simp +-zero h
"#;

/// One file of small programs, each headed by what it shows: one place, several instances in a round, several
/// rounds, instances that name a bound variable, a hypothesis, `←`, local equations, a lemma at its own level, a
/// law record, a side condition from the list, commutativity, which ends because it is applied only where the
/// term grows smaller, side conditions that hold by computation or that `simp` proves by the same rules, an
/// equation that unfolds a definition, which is applied once and not again to what it has left, places on which
/// the type of something beside them depends, a law lemma at its own level, a `where`-bound function named in the
/// list, and summands that differ in a field or a constructor.
#[test]
fn the_small_programs_are_admitted() {
    with(PROGRAMS, |c| {
        for n in 1..=51 {
            let name = format!("s{n}");
            let (s, k, m) = verdict(c, &name);
            assert_eq!(s, Status::Admitted, "{name}: {k:?} {m}");
        }
    });
}

/// No instance anywhere is a refusal, and so is a side that is a bare variable.
#[test]
fn what_cannot_be_applied_is_refused() {
    with(PROGRAMS, |c| {
        let (s, k, m) = verdict(c, "bad1");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        let (s, k, m) = verdict(c, "bad2");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("is a bare variable, which everything fits"),
            "{m}"
        );
        let (s, k, m) = verdict(c, "bad4");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteIntoPretype)),
            "{m}"
        );
        let (s, k, m) = verdict(c, "bad5");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{m}"
        );
        assert!(m.contains("a path over a line of types that varies"), "{m}");
        let (s, k, m) = verdict(c, "bad9");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{m}"
        );
        assert!(m.contains("a path over a line of types that varies"), "{m}");
        let (s, k, m) = verdict(c, "bad8");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
    });
}

/// Where an equation looks fitting and cannot be applied, the refusal says why, and does not say "no instance".
#[test]
fn an_equation_that_fits_and_cannot_be_applied_is_told_with_its_reason() {
    with(PROGRAMS, |c| {
        for (name, said) in [
            (
                "bad6",
                "a part looks like an instance of `e`, but the match does not settle one of its arguments",
            ),
            (
                "bad7",
                "shows one of its level parameters: write its level arguments",
            ),
        ] {
            let (s, k, m) = verdict(c, name);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{name}: {m}"
            );
            assert!(
                m.contains(said) && !m.contains("found no instance"),
                "{name}: {m}"
            );
        }
    });
}

/// The note on equations that were never applied names one that was applied only in a side condition's rounds that
/// came to no proof.
#[test]
fn what_was_applied_on_the_way_to_no_proof_counts_as_never_applied() {
    with(PROGRAMS, |c| {
        let d = (c.decls.iter().find(|d| d.name == "s31")).expect("declared");
        assert!(
            (d.notes.iter()).any(|(_, m)| m.contains("never applied")
                && m.contains("`+-suc`")
                && m.contains("`e`")),
            "{:?}",
            d.notes
        );
    });
}

/// A place that cannot be rewritten alone, because the type of something beside it depends on it, is left as it
/// stands and told in a note; the other places are rewritten. Where there is no other place the form is refused.
#[test]
fn a_place_that_the_kernel_refuses_is_left_alone_and_told() {
    with(PROGRAMS, |c| {
        let d = (c.decls.iter().find(|d| d.name == "s20")).expect("declared");
        assert!(
            d.notes.iter().any(|(_, m)| m.contains(
                "`simp` left alone at least one place where it could have applied `+-zero`: the kernel refuses the goal rewritten there"
            )),
            "{:?}",
            d.notes
        );
        let d = (c.decls.iter().find(|d| d.name == "s21")).expect("declared");
        assert!(
            !d.notes.iter().any(|(_, m)| m.contains("left alone")),
            "{:?}",
            d.notes
        );
        let (s, k, m) = verdict(c, "bad3");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
            "{m}"
        );
        assert!(
            m.contains(
                "`simp` could apply `+-zero` in the goal only where the kernel refuses what is rewritten"
            ),
            "{m}"
        );
        // the kernel's reason stands before the line of types, which can be long: a long message is cut at its end
        let opening = ". The line of types that the kernel refused, beneath `(i : 𝕀)`: `";
        let (before, line) = m.split_once(opening).unwrap_or_else(|| panic!("{m}"));
        let reason = before.split_once("depends on the place): ").map(|(_, r)| r);
        assert!(
            reason.is_some_and(|r| !r.is_empty()) && line.ends_with('`'),
            "{m}"
        );
    });
}

/// A step limit that stops a declaration inside `simp`'s rounds says so, with the list and the ways round.
#[test]
fn a_step_limit_inside_the_rounds_names_the_form_and_its_list() {
    let checked = |max_steps: Option<u64>| {
        antt_terms::with_large_stack(move |_| {
            let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
            check_file_with(
                PROGRAMS,
                CheckOptions::under(max_steps.map_or(limits, |n| limits.with_max_steps(n))),
            )
        })
    };
    let whole = (checked(None).decls.iter())
        .find(|d| d.name == "s22")
        .expect("declared")
        .steps
        .elaboration;
    // (from half of its steps on: under less, what it depends on is not admitted either)
    let refusals: Vec<String> = (4..8)
        .flat_map(|j| {
            let c = checked(Some(whole * j / 8));
            (c.decls.iter())
                .filter(|d| d.name == "s22")
                .flat_map(|d| d.errors.iter().map(|e| e.message.finding()))
                .collect::<Vec<_>>()
        })
        .collect();
    assert!(
        refusals.iter().any(|m| {
            m.contains("it stopped while deciding where the equations of `simp`'s list `(+-assoc, +-comm, +-left-comm)` apply in the goal")
                && m.contains("take out of the list what the proof does not need")
        }),
        "{whole}: {refusals:?}"
    );
}

/// Rounds that are seen, or taken, not to come to rest are refused early, and the refusal names the equations; forms that only
/// look so are left to run (spec §4.13, "What goes on for ever"). What each declaration is for stands beside it.
#[test]
fn rounds_that_are_seen_never_to_end_are_refused_at_once() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let peeled = format!("hd ({}S{})", "tl (".repeat(20), ")".repeat(20));
    let src = format!(
        "{prelude}
-- REFUSED: `e` puts back the very term that it has rewritten, round after round
abbrev ever1 : (g f : ℕ → ℕ) (e : (x : ℕ) → g x ≡ g (g x)) (a : ℕ) → f (g a) ≡ f (g a)
ever1 g f e a = simp e refl

-- REFUSED: two equations undo one another, so a round begins with the goal that an earlier one began with
abbrev ever2 : (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) (q : b ≡ a) → f a ≡ f a
ever2 f a b p q = simp (p, q) refl

data T : Type 0 where
  s : ℕ → T
  t0 : T

-- REFUSED: three do, at different places
abbrev ring : (Q : T → Type 0) (b c : ℕ) (p : t0 ≡ s b) (q : b ≡ c) (r : s c ≡ t0) → Q t0 → Q t0
ring Q b c p q r t = simp (p, q, r) t

data T9 : Type 0 where
  c0 c1 c2 c3 c4 c5 c6 c7 c8 : T9

-- REFUSED: the longest ring that is seen
abbrev r8 : (Q : T9 → Type 0) (e0 : c0 ≡ c1) (e1 : c1 ≡ c2) (e2 : c2 ≡ c3) (e3 : c3 ≡ c4) (e4 : c4 ≡ c5) (e5 : c5 ≡ c6) (e6 : c6 ≡ c7) (e7 : c7 ≡ c0) → Q c0
r8 Q e0 e1 e2 e3 e4 e5 e6 e7 = simp (e0, e1, e2, e3, e4, e5, e6, e7) ?

-- THE LIMIT: a longer one
abbrev r9 : (Q : T9 → Type 0) (e0 : c0 ≡ c1) (e1 : c1 ≡ c2) (e2 : c2 ≡ c3) (e3 : c3 ≡ c4) (e4 : c4 ≡ c5) (e5 : c5 ≡ c6) (e6 : c6 ≡ c7) (e7 : c7 ≡ c8) (e8 : c8 ≡ c0) → Q c0
r9 Q e0 e1 e2 e3 e4 e5 e6 e7 e8 = simp (e0, e1, e2, e3, e4, e5, e6, e7, e8) ?

-- ADMITTED, with a note: as `ever1`, in the rounds of `e`'s side condition, which is then not proved; `e` is not applied
abbrev ever3 : (f : ℕ → ℕ → ℕ) (g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ n → g n ≡ n) (loop : (n : ℕ) → h n ≡ h (h n)) (k : ℕ) → f (g k) (k + zero) ≡ f (g k) k
ever3 f g h e loop k = simp (e, loop, +-zero) refl

-- REFUSED for `outer`, and the note about `e`'s side condition is made all the same
abbrev ever6 : (f : ℕ → ℕ → ℕ) (g h w : ℕ → ℕ) (e : (n : ℕ) → h n ≡ n → g n ≡ n) (loop : (n : ℕ) → h n ≡ h (h n)) (outer : (n : ℕ) → w n ≡ w (w n)) (k : ℕ) → f (g k) (w k) ≡ f (g k) (w k)
ever6 f g h w e loop outer k = simp (e, loop, outer) refl

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

abbrev hd : List ℕ → ℕ
hd [] = zero
hd (x ∷ xs) = x

abbrev tl : List ℕ → List ℕ
tl [] = []
tl (x ∷ xs) = xs

-- COMES TO REST: each `tl` around the place uses up a layer that `e` puts
abbrev peel : (Q : ℕ → Type 0) (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → Q ({peeled})
peel Q a S e = simp e ?

-- COMES TO REST: the same in both ends of a path goal, which stand under faces
abbrev peel-in-a-path : (f : ℕ → ℕ) (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → f (hd (tl (tl (tl S)))) ≡ f a
peel-in-a-path f a S e = simp e refl

abbrev appn : (ℕ → ℕ) → ℕ → ℕ
appn f x = f x

abbrev pz : ℕ → ℕ
pz zero = zero
pz (suc n) = n

abbrev Kn : ℕ → ℕ
Kn m = pz zero

abbrev two-off : ℕ → ℕ
two-off zero = zero
two-off (suc zero) = zero
two-off (suc (suc k)) = Kn k

-- COMES TO REST: `appn` only stands for `f x`, but what that is turns on `f`, which here computes on what `e` puts
abbrev handed : (Q : ℕ → Type 0) (n : ℕ) (e : n ≡ suc n) → Q (appn two-off n)
handed Q n e = simp e ?

data U : Type 0 where
  g2 : ℕ → ℕ → U
  h3 : (ℕ → ℕ → ℕ → U) → U

data C : ℕ → Type 0 where
  cz : C zero

-- COMES TO REST: the second round's term is written as the first's, but under binders of what was put, so it names other
-- variables; a given proves the side condition for these two and for no third
abbrev deeper : (R : U → Type 0) (lem : (y w : ℕ) → C w → g2 y w ≡ h3 (λ z1 z2 z3. g2 z1 y)) (a : ℕ) (d : ℕ) (ha : C a) (b : ℕ) (hb : C b) → R (g2 b a)
deeper R lem a d ha b hb = simp (lem, ha, hb) ?

-- COMES TO REST: only the matcher's second reading applies `e`, so between two rounds that do, a round tries `f` around the place
abbrev between : (Q : ℕ → Type 0) (g : (ℕ → ℕ) → ℕ) (h : ℕ → ℕ) (a : ℕ) (e : (c : ℕ) → g (λ x. x + c) ≡ h (g (λ x. x + c))) (f : (y : ℕ) → h (h y) ≡ zero) → Q (g (λ x. x + a))
between Q g h a e f = simp (e, f) ?

shut-f : ℕ → ℕ
shut-f n = n

shut-g : ℕ → ℕ
shut-g zero = zero
shut-g (suc n) = n

-- REFUSED: as `ever1`, at and under calls of definitions that do not unfold here, which are stuck whatever their arguments are
abbrev ever5 : (e : (x : ℕ) → shut-g x ≡ shut-g (shut-g x)) (a : ℕ) → shut-f (shut-g a) ≡ shut-f (shut-g a)
ever5 e a = simp e refl

-- REFUSED: as `ever1`, in a list that has an equation in the other direction too
abbrev two-ways : (Q : List ℕ → Type 0) (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) (u : a ≡ zero) → Q S
two-ways Q a S e u = simp (e, ← u) ?
"
    );
    let c = antt_terms::with_large_stack(move |_| {
        check_file_with(
            &src,
            CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(100_000),
            ),
        )
    });
    for (name, says) in [
        (
            "ever1",
            "`e` has rewritten a term to one that contains that same term",
        ),
        (
            "ever5",
            "`e` has rewritten a term to one that contains that same term",
        ),
        (
            "ever6",
            "`outer` has rewritten a term to one that contains that same term",
        ),
        (
            "two-ways",
            "`e` has rewritten a term to one that contains that same term",
        ),
        ("ever2", "`p`, `q` undo one another"),
        ("ring", "`p`, `q`, `r` undo one another"),
        ("r8", "`e7` undo one another"),
    ] {
        let (s, k, m) = verdict(&c, name);
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{name}: {m}"
        );
        assert!(m.contains(says) && m.contains("for ever"), "{name}: {m}");
    }
    let (s, _, m) = verdict(&c, "ever3");
    assert_eq!(s, Status::Admitted, "{m}");
    let d = (c.decls.iter().find(|d| d.name == "ever3")).expect("reported");
    assert!(
        (d.notes.iter()).any(|(_, m)| m.contains("never applied `e`, `loop`"))
            && (d.notes.iter()).any(|(_, m)| m.contains("did not apply `e` at one place")
                && m.contains("`loop` has rewritten a term to one that contains that same term")),
        "{:?}",
        d.notes
    );
    let d = (c.decls.iter().find(|d| d.name == "ever6")).expect("reported");
    assert!(
        (d.notes.iter()).any(|(_, m)| m.contains("did not apply `e` at one place")),
        "{:?}",
        d.notes
    );
    let (s, _, m) = verdict(&c, "peel-in-a-path");
    assert_eq!(s, Status::Admitted, "{m}");
    for (name, left) in [
        ("peel", Some("Q (hd (a ∷ S))")),
        ("handed", None),
        ("deeper", None),
        ("between", Some("Q 0")),
    ] {
        let d = (c.decls.iter().find(|d| d.name == name)).expect("reported");
        assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
        if let Some(left) = left {
            assert_eq!(
                d.goals[0].goal.as_ref().expect("a goal").glued,
                left,
                "{name}"
            );
        }
    }
    let (s, _, m) = verdict(&c, "r9");
    assert_eq!(s, Status::Rejected, "{m}");
    assert!(m.contains("stopped at the step limit"), "{m}");
}

/// The test for an equation that puts its own term back is a rule of thumb (spec §4.13, "What goes on for ever", (ii)),
/// and this is the known kind of text that it loses. `hx` turns `x` into `f x`, round after round, in a branch of a
/// stuck `pick`. `+-suc` meanwhile brings the guard to a value, a `suc` a round, and then the branch is thrown away. Where that takes
/// three rounds the form is refused, though its rounds would come to rest. The refusal names `hx`, which the proof does not need.
#[test]
fn an_entry_that_runs_on_in_what_is_thrown_away_later_is_refused_all_the_same() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
data Bool : Type 0 where
  tt : Bool
  ff : Bool

abbrev le : ℕ → ℕ → Bool
le zero n = tt
le (suc m) zero = ff
le (suc m) (suc n) = le m n

abbrev pick : Bool → ℕ → ℕ → ℕ
pick tt x y = x
pick ff x y = y

abbrev two-rounds : (f : ℕ → ℕ) (k x : ℕ) (hx : x ≡ f x) → pick (le (suc (suc zero)) (k + suc (suc zero))) k x ≡ k
two-rounds f k x hx = simp (+-suc, hx) refl

abbrev three-rounds : (f : ℕ → ℕ) (k x : ℕ) (hx : x ≡ f x) → pick (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) k x ≡ k
three-rounds f k x hx = simp (+-suc, hx) refl

abbrev without-it : (f : ℕ → ℕ) (k x : ℕ) (hx : x ≡ f x) → pick (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) k x ≡ k
without-it f k x hx = simp +-suc refl
"
    );
    with(&src, |c| {
        for n in ["two-rounds", "without-it"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let (s, k, m) = verdict(c, "three-rounds");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        for says in [
            "`hx` has rewritten a term to one that contains that same term, and then that copy too, 3 rounds in a row",
            "by a rule of thumb, without proof",
            "Take `hx` out of the list",
        ] {
            assert!(m.contains(says), "{m}");
        }
    });
}

/// Whether an equation is taken to go on for ever (spec §4.13, "What goes on for ever", (ii)) does not turn on how the goal is written.
/// Each text but the last nests `e`'s term in a branch of a stuck `ite` or `keep` whose guard takes three rounds to settle. Such a text would
/// come to rest, and the rule of thumb refuses it all the same: all of them are refused. The last,
/// `two-rounds`, whose guard settles in two rounds, is admitted. In most of them the term also stands under `hd`, which uses up what is put
/// there. The texts of a group differ in whether the two places hold one value, in which of them the walk meets first, or in how the
/// goal writes the term.
#[test]
fn whether_an_equation_is_taken_to_go_on_for_ever_does_not_turn_on_how_the_goal_is_written() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

data Bool : Type 0 where
  tt : Bool
  ff : Bool

abbrev le : ℕ → ℕ → Bool
le zero n = tt
le (suc m) zero = ff
le (suc m) (suc n) = le m n

abbrev ite : Bool → List ℕ → List ℕ → List ℕ
ite tt x y = x
ite ff x y = y

abbrev hd : List ℕ → ℕ
hd [] = zero
hd (x ∷ xs) = x

data Two : Type 0 where
  mk : ℕ → List ℕ → Two
  km : List ℕ → ℕ → Two

data Pr : Type 0 where
  pr : List ℕ → List ℕ → Pr

abbrev use1 : Pr → ℕ
use1 (pr x y) = hd x

abbrev snd2 : Pr → List ℕ
snd2 (pr x y) = y

abbrev keep : Bool → Pr → List ℕ
keep tt p = []
keep ff p = snd2 p

abbrev both : ℕ → List ℕ → List ℕ
both k x = hd x ∷ ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] x

abbrev ts : (List ℕ → List ℕ) → List ℕ → List ℕ
ts t S = t S

-- a term that stands twice: two values, or one
abbrev written-out : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → hd (t S) ∷ ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] (t S) ≡ a ∷ []
written-out t k a S e = simp (+-suc, e) refl

abbrev by-a-let : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → (let x : List ℕ = t S in hd x ∷ ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] x) ≡ a ∷ []
by-a-let t k a S e = simp (+-suc, e) refl

abbrev by-a-call : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → both k (t S) ≡ a ∷ []
by-a-call t k a S e = simp (+-suc, e) refl

-- shared two deep
abbrev written-out-2 : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → mk (use1 (pr (t S) (t S))) (keep (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) (pr (t S) (t S))) ≡ mk a []
written-out-2 t k a S e = simp (+-suc, e) refl

abbrev by-two-lets : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → (let x : List ℕ = t S in let y : Pr = pr x x in mk (use1 y) (keep (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) y)) ≡ mk a []
by-two-lets t k a S e = simp (+-suc, e) refl

-- the order of the walk: a constructor's arguments, and a variable's
abbrev con-1 : (k a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → mk (hd S) (ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] S) ≡ mk a []
con-1 k a S e = simp (+-suc, e) refl

abbrev con-2 : (k a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → km (ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] S) (hd S) ≡ km [] a
con-2 k a S e = simp (+-suc, e) refl

abbrev var-1 : (f : ℕ → List ℕ → Two) (k a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → f (hd S) (ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] S) ≡ f a []
var-1 f k a S e = simp (+-suc, e) refl

abbrev var-2 : (f : List ℕ → ℕ → Two) (k a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → f (ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] S) (hd S) ≡ f [] a
var-2 f k a S e = simp (+-suc, e) refl

-- how the goal writes the term
abbrev as-the-equation-has-it : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] (t S) ≡ []
as-the-equation-has-it t k a S e = simp (+-suc, e) refl

abbrev through-an-abbreviation : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] (ts t S) ≡ []
through-an-abbreviation t k a S e = simp (+-suc, e) refl

-- ADMITTED: the guard settles in two rounds
abbrev two-rounds : (k a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → hd S ∷ ite (le (suc (suc zero)) (k + suc (suc zero))) [] S ≡ a ∷ []
two-rounds k a S e = simp (+-suc, e) refl
"
    );
    with(&src, |c| {
        for n in [
            "written-out",
            "by-a-let",
            "by-a-call",
            "written-out-2",
            "by-two-lets",
            "con-1",
            "con-2",
            "var-1",
            "var-2",
            "as-the-equation-has-it",
            "through-an-abbreviation",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {m}"
            );
            assert!(
                m.contains("`e` has rewritten a term to one that contains that same term"),
                "{n}: {m}"
            );
        }
        let (s, k, m) = verdict(c, "two-rounds");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
    });
}

/// What a stuck eliminator waits on is a place (spec §4.13, "Where it looks"). A definition by clauses that has fired
/// leaves such an eliminator under no call, and so does a definition that the list names. What it waits on may be a variable, a
/// call that does not unfold here, a stuck call (which is shown as a call), or another such eliminator.
#[test]
fn what_a_stuck_eliminator_waits_on_is_a_place() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

infixr 5 ◌++◌
abbrev ◌++◌ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

abbrev ++-nil : (xs : List ℕ) → xs ++ [] ≡ xs
++-nil [] = refl
++-nil (x ∷ xs) = ap (λ t. x ∷ t) (++-nil xs)

abbrev mapid : List ℕ → List ℕ
mapid [] = []
mapid (x ∷ xs) = x ∷ mapid xs

length : List ℕ → ℕ
length [] = zero
length (x ∷ xs) = suc (length xs)

abbrev sec : List ℕ → ℕ
sec [] = zero
sec (x ∷ []) = zero
sec (x ∷ y ∷ xs) = y

abbrev pad : ℕ → List ℕ → List ℕ
pad zero x = x
pad (suc n) x = zero ∷ pad n x

shut : List ℕ → List ℕ
shut xs = xs

abbrev gE : ℕ → ℕ → ℕ
gE n m = elim (n + m) [ zero ↦ zero | suc k ↦ k ]

abbrev plus : (k j m : ℕ) (d : k ≡ j) → suc k + m ≡ suc (j + m)
plus k j m d = simp d refl

abbrev at-a-hypothesis : (k j m : ℕ) (d : k ≡ j) (h : suc k + m ≡ zero) → suc (j + m) ≡ zero
at-a-hypothesis k j m d h = simp d at h

abbrev append : (a : ℕ) (T U W : List ℕ) (d : T ≡ U) → (a ∷ T) ++ W ≡ a ∷ (U ++ W)
append a T U W d = simp d refl

length-2 : (a : ℕ) (T U : List ℕ) (d : T ≡ U) → length (a ∷ a ∷ T) ≡ suc (suc (length U))
unfolding length
length-2 a T U d = simp d refl

abbrev two-rounds : (a b : ℕ) (S T U : List ℕ) (e : S ≡ a ∷ T) (d : T ≡ b ∷ U) → mapid S ≡ a ∷ b ∷ mapid U
two-rounds a b S T U e d = simp (e, d) refl

abbrev second : (a b : ℕ) (S T U : List ℕ) (e : S ≡ a ∷ T) (d : T ≡ b ∷ U) → sec S ≡ b
second a b S T U e d = simp (e, d) refl

abbrev shut-call : (a : ℕ) (T U : List ℕ) (d : shut T ≡ U) → mapid (a ∷ shut T) ≡ a ∷ mapid U
shut-call a T U d = simp d refl

abbrev counter : (k : ℕ) (x : List ℕ) → pad (k + suc (suc zero)) x ≡ zero ∷ zero ∷ pad (k + zero) x
counter k x = simp +-suc refl

abbrev stuck-call : (a : ℕ) (T : List ℕ) → mapid (a ∷ (T ++ [])) ≡ a ∷ mapid T
stuck-call a T = simp ++-nil refl

abbrev second-eliminator : (k j m n : ℕ) (d : k + m ≡ j) → (suc k + m) + n ≡ suc (j + n)
second-eliminator k j m n d = simp d refl

abbrev third-eliminator : (k j m n p : ℕ) (d : (k + m) + n ≡ j) → ((suc k + m) + n) + p ≡ suc (j + p)
third-eliminator k j m n p d = simp d refl

abbrev at-every-layer : (k m n : ℕ) → (suc (k + zero) + (m + zero)) + (n + zero) ≡ suc ((k + m) + n)
at-every-layer k m n = simp +-zero refl

abbrev named : (f : ℕ → ℕ) (a b c : ℕ) → a + b ≡ c → f (elim c [ zero ↦ zero | suc k ↦ k ]) ≡ zero → f (gE a b) ≡ zero
named f a b c e t = simp (e, gE) t

abbrev named-argument : (f : ℕ → ℕ) (a : ℕ) → f (elim a [ zero ↦ zero | suc k ↦ k ]) ≡ zero → f (gE (a + zero) zero) ≡ zero
named-argument f a t = simp (gE, +-zero) t
"
    );
    with(&src, |c| {
        for n in [
            "plus",
            "at-a-hypothesis",
            "append",
            "length-2",
            "two-rounds",
            "second",
            "shut-call",
            "counter",
            "stuck-call",
            "second-eliminator",
            "third-eliminator",
            "at-every-layer",
            "named",
            "named-argument",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
    });
}

/// The record under a projection is a place too (spec §4.13, "Where it looks"): a variable, a call whose arguments are found there, and what stands inside
/// that call. An equation that puts its own side back there, at the same arguments, is refused by name and not at the step limit: whether the projection then computes or stays
/// stuck, and where the field is a path that is applied. An unfolding lemma, which goes on at other arguments in each round, runs a machine to its end.
#[test]
fn the_record_under_a_projection_is_a_place() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
record R : Type 0 where
  val : ℕ
  k : ℕ

data P : ℕ → Type 0 where
  p : (n : ℕ) → P n

wrap : R → R
wrap r = r

wrap-is : (r : R) → wrap r ≡ r
unfolding wrap
wrap-is r = refl

data Ok : R → Type 0 where
  ok : (r : R) → Ok r

wrap-if : (r : R) → Ok r → wrap r ≡ r
unfolding wrap
wrap-if r o = refl

a-variable : (r q : R) (e : r ≡ q) (h : P q.val) → P r.val
a-variable r q e h = simp e h

at-a-hypothesis : (r q : R) (e : r ≡ q) (h : P r.val) → P q.val
at-a-hypothesis r q e h = simp e at h

two-projections : (r q : ℕ × (ℕ × ℕ)) (e : r ≡ q) (h : P q.1.0) → P r.1.0
two-projections r q e h = simp e h

a-call : (n m : ℕ) → (wrap (record {{ val = n; k = m }})).val ≡ n
a-call n m = simp wrap-is

inside-the-call : (r : R) (h : P r.val) → P (wrap (wrap r)).val
inside-the-call r h = simp wrap-is h

with-a-premise : (n m : ℕ) → (wrap (record {{ val = n; k = m }})).val ≡ n
with-a-premise n m = simp (wrap-if, ok)

comes-to-rest : (X : R) (e : X ≡ record {{ val = zero; k = X.k }}) (h : P zero) → P X.val
comes-to-rest X e h = simp e h

computes-back : (X : R) (e : X ≡ record {{ val = X.val; k = zero }}) (h : P zero) → P X.val
computes-back X e h = simp e h

stays-stuck : (X : R) (e : X ≡ wrap X) (h : P zero) → P X.val
stays-stuck X e h = simp e h

one-entry-with-a-comma : (X : R) (e : (n : ℕ) (c : R × ℕ) → X ≡ record {{ val = X.val; k = zero }}) (h : P zero) → P X.val
one-entry-with-a-comma X e h = simp (e zero (X, zero)) h

record W : Type 0 where
  pth : zero ≡ zero
  m : ℕ

a-field-that-is-a-path : (g : W → ℕ → ℕ) (X : W) (e : X ≡ record {{ pth = λ i. X.pth i + zero; m = zero }}) (i : 𝕀) → g X (X.pth i) ≡ g (record {{ pth = λ i. X.pth i + zero; m = zero }}) (X.pth i)
a-field-that-is-a-path g X e i = simp e refl

record M : Type 0 where
  pc : ℕ
  acc : ℕ

abbrev stepc : ℕ → ℕ → M
stepc zero a = record {{ pc = zero; acc = a }}
stepc (suc n) a = record {{ pc = n; acc = suc a }}

abbrev step : M → M
step s = stepc s.pc s.acc

run-to-the-end : (run : M → M) (halt : (a : ℕ) → run (record {{ pc = zero; acc = a }}) ≡ record {{ pc = zero; acc = a }}) (unf : (s : M) → run s ≡ record {{ pc = (run (step s)).pc; acc = (run (step s)).acc }}) → (run (record {{ pc = suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))); acc = zero }})).acc ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))
run-to-the-end run halt unf = simp (halt, unf) refl

another-field-ends-it : (h f : R → R) (e : (x : R) → f x ≡ record {{ val = (f (h x)).k; k = zero }}) (x : R) (w : P zero) → P (f x).val
another-field-ends-it h f e x w = simp e w
"
    );
    with(&src, |c| {
        for n in [
            "a-variable",
            "at-a-hypothesis",
            "two-projections",
            "a-call",
            "inside-the-call",
            "with-a-premise",
            "comes-to-rest",
            "another-field-ends-it",
            // (nine rounds of an unfolding lemma, each on the last one's result, and then the halted state's equation)
            "run-to-the-end",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let (s, _, m) = verdict(c, "computes-back");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(
            m.contains("what `e` rewrites a term to computes back to that term"),
            "{m}"
        );
        // (one equation, though its entry is written with a comma)
        let (s, _, m) = verdict(c, "one-entry-with-a-comma");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("computes back to that term"), "{m}");
        for n in ["stays-stuck", "a-field-that-is-a-path"] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Rejected, "{n}: {m}");
            assert!(m.contains("3 rounds in a row"), "{n}: {m}");
        }
    });
}

/// Eliminators that wait on one another are one spine, and the walk goes through it in one pass. `((suc k + m) + m) + …`, 128 deep, fires
/// at every layer and leaves 128 of them. Were the spine typed again from its head at each, the steps would grow with the square of
/// the depth, and the form would meet the limit that is set here.
#[test]
fn eliminators_that_wait_on_one_another_are_walked_in_one_pass() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let (mut l, mut r) = ("suc k + m".to_string(), "j + m".to_string());
    for _ in 1..128 {
        (l, r) = (format!("({l}) + m"), format!("({r}) + m"));
    }
    let src = format!(
        "{prelude}
abbrev tower : (k j m : ℕ) (d : k ≡ j) → {l} ≡ suc ({r})
tower k j m d = simp d refl
"
    );
    let c = antt_terms::with_large_stack(move |_| {
        check_file_with(
            &src,
            CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(300_000),
            ),
        )
    });
    let (s, k, m) = verdict(&c, "tower");
    assert_eq!(s, Status::Admitted, "{k:?} {m}");
}

/// A goal that grows large when its definitions are opened: `gN f x` is a tree of 2ᴺ leaves, no two of whose calls are written alike (the walk opens a
/// call once for each way that it is written). `simp` meets the limit. Each way round that the refusal names
/// is run here, in its order: the `simp` in a function that takes the large term as a parameter; the definition kept from unfolding, by taking it off
/// the `unfolding` line and by taking `abbrev` off it; a shorter list. `rw` is not among them: it walks the same unfolded goal, and meets the limit
/// sooner.
#[test]
fn the_ways_round_a_limit_are_ways_round() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let family = |mark: &str, to: usize| {
        let mut text = format!("{mark}g0 : (ℕ → ℕ → ℕ) → ℕ → ℕ\ng0 f x = x\n\n");
        for n in 1..=to {
            let m = n - 1;
            text += &format!(
                "{mark}g{n} : (ℕ → ℕ → ℕ) → ℕ → ℕ\ng{n} f x = f (g{m} f (f x zero)) (g{m} f (suc x))\n\n"
            );
        }
        text
    };
    let goal =
        |n: usize| format!("(f : ℕ → ℕ → ℕ) (x y : ℕ) → f (g{n} f x) (y + zero) ≡ f (g{n} f x) y");
    let check = |src: String| {
        antt_terms::with_large_stack(move |_| {
            check_file_with(
                &src,
                CheckOptions::under(
                    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                        .with_max_steps(100_000),
                ),
            )
        })
    };
    let whole = |c: &Checked, n: &str| {
        let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
        d.errors[0].message.to_string()
    };
    let at_a_limit = Some(EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit));
    let admitted = |c: &Checked, n: &str| {
        let (s, k, m) = verdict(c, n);
        assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
    };
    let open = check(format!(
        "{prelude}{}by-simp : {goal}
by-simp f x y = simp +-zero refl

by-rw : {goal}
by-rw f x y = rw +-zero refl

as-a-parameter : {goal}
as-a-parameter f x y = over (g13 f x)
  where
    over : (t : ℕ) → f t (y + zero) ≡ f t y
    over t = simp +-zero refl
",
        family("abbrev ", 13),
        goal = goal(13)
    ));
    let (s, k, _) = verdict(&open, "by-simp");
    assert_eq!((s, k), (Status::Rejected, at_a_limit.clone()));
    let said = whole(&open, "by-simp");
    assert!(
        said.contains("It was in its first round. Ways round it: do the `simp` in a function that takes the term that grows large as a parameter (a `where`-function will do); or keep the definition that grows large from unfolding here (take it off the `unfolding` line, or take `abbrev` off it); or take out of the list what the proof does not need"),
        "{said}"
    );
    assert!(!said.contains("with `rw`"), "{said}");
    let (s, k, m) = verdict(&open, "by-rw");
    assert_eq!((s, k), (Status::Rejected, at_a_limit.clone()), "{m}");
    // (it stopped in its search of the goal, as `simp` did)
    let said = whole(&open, "by-rw");
    assert!(said.contains("left endpoint"), "{said}");
    admitted(&open, "as-a-parameter");
    // kept from unfolding
    let names: Vec<String> = (0..=13).map(|n| format!("g{n}")).collect();
    let shut = check(format!(
        "{prelude}{}on-the-line : {goal}
unfolding {}
on-the-line f x y = simp +-zero refl

off-the-line : {goal}
off-the-line f x y = simp +-zero refl
",
        family("", 13),
        names.join(" "),
        goal = goal(13)
    ));
    let (s, k, m) = verdict(&shut, "on-the-line");
    assert_eq!((s, k), (Status::Rejected, at_a_limit.clone()), "{m}");
    admitted(&shut, "off-the-line");
    // a shorter list (`e` fits at every left branch of the tree, and the proof does not need it), and `rw`, which passes by what lacks `y`
    let smaller = check(format!(
        "{prelude}{}a-long-list : (f : ℕ → ℕ → ℕ) (e : (a : ℕ) → f a zero ≡ a) (x y : ℕ) → f (g10 f x) (y + zero) ≡ f (g10 f x) y
a-long-list f e x y = simp (e, +-zero) refl

a-short-list : (f : ℕ → ℕ → ℕ) (e : (a : ℕ) → f a zero ≡ a) (x y : ℕ) → f (g10 f x) (y + zero) ≡ f (g10 f x) y
a-short-list f e x y = simp +-zero refl

by-rw : {goal}
by-rw f x y = rw +-zero refl
",
        family("abbrev ", 10),
        goal = goal(10)
    ));
    let (s, k, m) = verdict(&smaller, "a-long-list");
    assert_eq!((s, k), (Status::Rejected, at_a_limit.clone()), "{m}");
    admitted(&smaller, "a-short-list");
    admitted(&smaller, "by-rw");
}

/// An equation that puts its own term back where a recursion waits goes on for ever. The rule of thumb sees it, since a place that an
/// eliminator waits on counts as that eliminator (spec §4.13, "What goes on for ever", (ii)). Layers that are used
/// up with nothing put around them come to rest. So does `take`, which takes its bound apart first. `ekat` takes the list apart first: `list-first` would come to rest too, and is refused;
/// the round at the call as it is written does not count, so `list-first-2` ends in time.
#[test]
fn an_equation_that_feeds_a_recursion_for_ever_is_refused_by_name() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

infixr 5 ◌++◌
abbrev ◌++◌ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

abbrev ++-nil : (xs : List ℕ) → xs ++ [] ≡ xs
++-nil [] = refl
++-nil (x ∷ xs) = ap (λ t. x ∷ t) (++-nil xs)

abbrev mapid : List ℕ → List ℕ
mapid [] = []
mapid (x ∷ xs) = x ∷ mapid xs

abbrev len : List ℕ → ℕ
len [] = zero
len (x ∷ xs) = suc (len xs)

abbrev hd : List ℕ → ℕ
hd [] = zero
hd (x ∷ xs) = x

abbrev tl : List ℕ → List ℕ
tl [] = []
tl (x ∷ xs) = xs

abbrev nth4 : List ℕ → ℕ
nth4 [] = zero
nth4 (x ∷ []) = zero
nth4 (x ∷ y ∷ []) = zero
nth4 (x ∷ y ∷ z ∷ []) = zero
nth4 (x ∷ y ∷ z ∷ w ∷ xs) = w

abbrev take : ℕ → List ℕ → List ℕ
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs

abbrev ekat : List ℕ → ℕ → List ℕ
ekat [] n = []
ekat (x ∷ xs) zero = []
ekat (x ∷ xs) (suc n) = x ∷ ekat xs n

abbrev map : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → mapid S ≡ a ∷ mapid S
map a S e = simp e refl

abbrev with-an-argument : (a : ℕ) (S W : List ℕ) (e : S ≡ a ∷ S) → S ++ W ≡ a ∷ (S ++ W)
with-an-argument a S W e = simp e refl

abbrev two-deep : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → len (mapid S) ≡ suc (len (mapid S))
two-deep a S e = simp e refl

abbrev once : (P : List ℕ → Type 0) (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) (h : P (a ∷ mapid S)) → P (mapid S)
once P a S e h = simp e h

abbrev once-by-rw : (P : List ℕ → Type 0) (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) (h : P (a ∷ mapid S)) → P (mapid S)
once-by-rw P a S e h = rw e h

abbrev fourth : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → nth4 S ≡ a
fourth a S e = simp e refl

abbrev under-tails : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → hd (tl (tl (tl (tl (mapid S))))) ≡ a
under-tails a S e = simp e refl

abbrev take-3 : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → take (suc (suc (suc zero))) S ≡ a ∷ a ∷ a ∷ []
take-3 a S e = simp e refl

abbrev take-4 : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → take (suc (suc (suc (suc zero)))) S ≡ a ∷ a ∷ a ∷ a ∷ []
take-4 a S e = simp e refl

abbrev list-first : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → ekat S (suc (suc (suc zero))) ≡ a ∷ a ∷ a ∷ []
list-first a S e = simp e refl

abbrev list-first-2 : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → ekat S (suc (suc zero)) ≡ a ∷ a ∷ []
list-first-2 a S e = simp e refl

abbrev last : ℕ → ℕ → List ℕ → ℕ
last zero y l = y
last (suc n) y [] = y
last (suc n) y (x ∷ l) = last n x l

abbrev last-9 : (a b : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → last (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) b S ≡ a
last-9 a b S e = simp e refl
"
    );
    with(&src, |c| {
        for n in [
            "once-by-rw",
            "fourth",
            "under-tails",
            "take-3",
            "take-4",
            "list-first-2",
            "last-9",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        for n in ["map", "with-an-argument", "two-deep", "once", "list-first"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {m}"
            );
            assert!(m.contains("by a rule of thumb, without proof"), "{n}: {m}");
        }
    });
}

/// Nothing but the task's limits ends the rounds of equations that go on for ever in a way that is not seen. The refusal
/// there says how many rounds were made, names the equations of the last, and says what to do with such an equation.
#[test]
fn equations_that_go_on_for_ever_unseen_end_at_the_step_limit_and_are_named() {
    // (Two equations that feed one another, and each round rewrites another term than the last. Neither holds an instance of its own
    // side.)
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
ever4 : (f g : ℕ → ℕ) (ping : (x : ℕ) → f x ≡ g (suc x)) (pong : (x : ℕ) → g x ≡ f (suc x)) (n : ℕ) → f n ≡ f n
ever4 f g ping pong n = simp (ping, pong) refl
"
    );
    let c = antt_terms::with_large_stack(move |_| {
        check_file_with(
            &src,
            CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(100_000),
            ),
        )
    });
    let (s, _, m) = verdict(&c, "ever4");
    assert_eq!(s, Status::Rejected, "{m}");
    assert!(
        m.contains("stopped at the step limit")
            && m.contains("it stopped while deciding where the equations of `simp`'s list")
            && m.contains("round(s), the last by `p")
            && m.contains("go on for ever, and only a limit ends them"),
        "{m}"
    );
}

/// A law that permutes its variables is applied only where that makes the term smaller, also where the entry applies it to
/// a call that holds an implicit argument. That argument is a metavariable, solved, which stands for its solution. (Otherwise
/// the law counts as no permutation and is applied until the step limit.) In `sorted` the law would not make the goal
/// smaller, so the form is refused. In `unsorted` it is applied once, which leaves `sorted`'s goal. The
/// refusal quotes the entry whole, with the bracket that ends it.
///
/// A `where`-bound function is a solved metavariable too, but a definition: it is held as it is written. So `wdbl m ≡ m + m`
/// is no permutation, and is applied (`unfolds`), while `g a b ≡ g b a` is one (`swaps`). In `both` the implicit argument of
/// `tk-swap p` stands for a call of a `where`-bound function, on either side.
#[test]
fn a_law_is_seen_to_permute_through_an_implicit_argument_and_a_where_bound_function() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
record Comm (G : Type 0) : Type 0 where
  mul : G → G → G
  swap : (a b c : G) → mul a (mul b c) ≡ mul b (mul a c)

abbrev same : {{G : Type 0}} → Comm G → Comm G
same S = S

abbrev law : {{G : Type 0}} (S : Comm G) (a b c : G) → S.mul a (S.mul b c) ≡ S.mul b (S.mul a c)
law S = S.swap

abbrev sorted : (N : Comm ℕ) (Q : ℕ → Type 0) (a b c : ℕ) → Q ((same N).mul a ((same N).mul b c))
sorted N Q a b c = simp (law (same N)) ?

abbrev unsorted : (N : Comm ℕ) (Q : ℕ → Type 0) (a b c : ℕ) → Q ((same N).mul b ((same N).mul a c))
unsorted N Q a b c = simp (law (same N)) ?

abbrev unfolds : (Q : ℕ → Type 0) (k : ℕ) → Q (k + k) → Q (k + k)
unfolds Q k q = go
  where
    wdbl : ℕ → ℕ
    wdbl m = m + m
    wdbl-def : (m : ℕ) → wdbl m ≡ m + m
    wdbl-def m = refl
    go : Q (wdbl k)
    go = simp wdbl-def q

abbrev swaps : (Q : ℕ → Type 0) (j k : ℕ) → Q (j + k) → Q (j + k)
swaps Q j k q = q
  where
    g : ℕ → ℕ → ℕ
    g a b = a + b
    go : ((a b : ℕ) → g a b ≡ g b a) → Q (g j k)
    go c = simp c ?

data W (n : ℕ) : Type 0 where
  w : W n

abbrev Tk : {{n : ℕ}} → W n → ℕ → ℕ → ℕ
Tk x a b = zero

abbrev tk-swap : {{n : ℕ}} (x : W n) (a b : ℕ) → Tk x a b ≡ Tk x b a
tk-swap x a b = refl

abbrev both : (Q : ℕ → Type 0) (j k : ℕ) → Q zero → Q zero
both Q j k q = q
  where
    h : ℕ → ℕ
    h m = m + zero
    go : (p : W (h k)) → Q (Tk p j k) → Q (Tk p k j)
    go p r = simp (tk-swap p) r
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "sorted");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(
            m.contains("`law (same N)` permutes or repeats its variables"),
            "{m}"
        );
        let d = (c.decls.iter().find(|d| d.name == "unsorted")).expect("reported");
        assert!(d.errors.is_empty(), "{:?}", d.errors);
        let left = &d.goals[0].goal.as_ref().expect("a goal").glued;
        assert!(
            left.contains(".mul a (") && left.ends_with(".mul b c))"),
            "{left}"
        );
        let (s, _, m) = verdict(c, "unfolds");
        assert_eq!(s, Status::Admitted, "{m}");
        let (s, k, m) = verdict(c, "swaps");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(m.contains("`c` permutes or repeats its variables"), "{m}");
        let (s, _, m) = verdict(c, "both");
        assert_eq!(s, Status::Admitted, "{m}");
    });
}

/// A round has no endpoint, so it skips nothing: a closed instance is found under a face as it is under none.
#[test]
fn a_closed_instance_under_a_face_is_found() {
    let src = "\
infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data Seg : Type 0 where
  l : Seg
  r : Seg
  seg : (i : 𝕀) → Seg [ i = 0 ↦ l | i = 1 ↦ r ]

abbrev l≡r : l ≡ r
l≡r = λ i. seg i

abbrev under-a-face : (i : 𝕀) (P : ([ i = 0 ] → Seg) → Type 0) → P ([ i = 0 ↦ r ]) → P ([ i = 0 ↦ l ])
under-a-face i P h = simp l≡r h

abbrev under-none : (P : Seg → Type 0) → P r → P l
under-none P h = simp l≡r h

abbrev by-rw : (i : 𝕀) (P : ([ i = 0 ] → Seg) → Type 0) → P ([ i = 0 ↦ r ]) → P ([ i = 0 ↦ l ])
by-rw i P h = rw l≡r h

abbrev left-one : (i : 𝕀) (P : ([ i = 0 ] → Seg) → Seg → Type 0) → P ([ i = 0 ↦ l ]) r → P ([ i = 0 ↦ l ]) l
left-one i P h = simp l≡r h
";
    with(src, |c| {
        for n in ["under-a-face", "under-none", "by-rw"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (both are rewritten, so an `h` that keeps the one under the face does not fit)
        let (s, k, m) = verdict(c, "left-one");
        assert_eq!((s, k), (Status::Rejected, Some(EK::TypeMismatch)), "{m}");
    });
}

/// The instance in scope is not the goal's: the refusal says how to give the other, also beside a name that does not unfold.
#[test]
fn where_the_goal_has_another_instance_the_refusal_says_to_write_it() {
    let src = "infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data N : Type 0 where
  z : N
  s : N → N

record Mon (A : Type 0) : Type 0 where
  e : A

instance abbrev mp : Mon N
mp = record { e = z }

abbrev mx : Mon N
mx = record { e = s z }

size : {A : Type 0} → (A → A) → N
size f = z

map-e : {A : Type 0} ⦃m : Mon A⦄ → size (λ (x : A). m.e) ≡ z
unfolding size
map-e = λ _. z

other : N → N
other n = n

ruleset both = (map-e, other)

alone : (P : N → Type 0) → P z → P (size (λ x. mx.e))
alone P h = simp map-e h

beside : (P : N → N → Type 0) → P z (other z) → P (size (λ x. mx.e)) (other z)
beside P h = simp both h

written : (P : N → N → Type 0) → P z (other z) → P (size (λ x. mx.e)) (other z)
written P h = simp (map-e ⦃m = mx⦄) h

listed : (P : N → N → Type 0) → P z (other z) → P (size (λ x. mx.e)) (other z)
listed P h = simp (map-e, mx) h
";
    with(src, |c| {
        for n in ["alone", "beside"] {
            let d = c.decls.iter().find(|d| d.name == n).expect("a report");
            let told = d.errors[0].message.to_string();
            assert!(told.contains("or the goal has another, write it"), "{told}");
        }
        for n in ["written", "listed"] {
            assert_eq!(verdict(c, n).0, Status::Admitted, "{n}");
        }
    });
}

/// An entry that is no equation that `simp` can apply (a function whose type ends in no path; one whose side is a bare
/// variable) is a given. If it fills no argument either, a note says so.
#[test]
fn an_entry_that_does_nothing_is_told() {
    with(PROGRAMS, |c| {
        let d = (c.decls.iter().find(|d| d.name == "s39")).expect("declared");
        assert!(
            (d.notes.iter()).any(|(_, m)| m
                .contains("`simp` made no use of `d`, `x`: what is named there is no equation")),
            "{:?}",
            d.notes
        );
        for n in ["s42", "s43", "s44"] {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            assert!(
                (d.notes.iter()).any(|(_, m)| m.contains("`simp` made no use of `d`")),
                "{n}: {:?}",
                d.notes
            );
        }
        for n in ["s37", "s38", "s41"] {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            assert!(
                !d.notes.iter().any(|(_, m)| m.contains("made no use of")),
                "{n}: {:?}",
                d.notes
            );
        }
    });
}

/// What a call of `simp` used is shown at the tactic's name, where it is asked for (hover, `antt info`): the entries that were
/// used, in the list's order, with a set's members in the place of the set's name. An idle member and an idle entry are left
/// out; a `←`, a given that filled an argument, a fact that proved a side condition and a definition to open are kept. And a call with the list that is shown is admitted too, and uses all of it.
#[test]
fn what_simp_used_is_shown_at_its_name() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let lemmas = "
abbrev dbl : ℕ → ℕ
dbl n = n + n

data Pos : ℕ → Type 0 where
  pos : (n : ℕ) → Pos (suc n)

pos-suc : (n : ℕ) → Pos (suc n)
pos-suc n = pos n

ruleset Arith = (+-zero, +-suc, pos-suc)
";
    let call = |list: &str| {
        format!(
            "{prelude}{lemmas}
abbrev t : (f g : ℕ → ℕ) (e : (n : ℕ) → Pos n → g n ≡ n) (idle : (n : ℕ) → f (f n) ≡ n) (k : ℕ) → f (g (suc k) + zero) ≡ f (suc k)
t f g e idle k = simp {list} refl
"
        )
    };
    let other = |list: &str| {
        format!(
            "{prelude}{lemmas}
abbrev t : (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (e : (n : ℕ) → Pos n → g n ≡ n) (m k n : ℕ) (h : Pos m) (spare : Pos k) → f (g m) (suc (k + n)) ≡ f m (k + suc n)
t f g e m k n h spare = simp {list} refl
"
        )
    };
    let shown = |src: String| {
        antt_terms::with_large_stack(move |_| {
            let opts = CheckOptions {
                record_info: true,
                ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            };
            let c = check_file_with(&src, opts);
            let (s, _, m) = verdict(&c, "t");
            assert_eq!(s, Status::Admitted, "{m}");
            let note =
                (c.info.iter().find(|i| i.ty.starts_with("`simp`: "))).expect("what simp used");
            assert_eq!(
                &src[note.span.start as usize..note.span.end as usize],
                "simp"
            );
            note.ty.clone()
        })
    };
    let first = shown(call("(idle, Arith, e)"));
    assert!(
        first.ends_with("3 of the 5 entries of its list were used (each member of a set counts as an entry): `(+-zero, pos-suc, e)`"),
        "{first}"
    );
    // (a member that a variable hides at the call is not written bare)
    let hidden = shown(call("(idle, Arith, e)").replace("idle", "pos-suc"));
    assert!(!hidden.contains("(+-zero, pos-suc, e)"), "{hidden}");
    let again = shown(call("(+-zero, pos-suc, e)"));
    assert!(again.contains("3 of the 3 entries"), "{again}");
    let first = shown(other("(e, h, spare, ← +-suc, dbl)"));
    assert!(
        first.contains("4 of the 5 entries") && first.ends_with("`(e, h, ← +-suc, dbl)`"),
        "{first}"
    );
    let again = shown(other("(e, h, ← +-suc, dbl)"));
    assert!(again.contains("4 of the 4 entries"), "{again}");
    // (`e` fits `h a`, on which the type of `v` depends, so the kernel refuses the goal rewritten there and the place is left
    // alone: `e` holds it all the same, and so does the given that filled `e`'s argument)
    let held = shown(format!(
        "{prelude}{lemmas}
abbrev t : (U : ℕ → Type 0) (T : (m : ℕ) → U m → ℕ → Type 0) (h : ℕ → ℕ) (e : (x : ℕ) → Pos x → h x ≡ x) (a n : ℕ) (hp : Pos a) (v : U (h a)) → T (h a) v n → T (h a) v (n + zero)
t U T h e a n hp v x = simp (+-zero, e, hp) x
"
    ));
    assert!(held.ends_with("`(+-zero, e, hp)`"), "{held}");
}

/// At a place `simp` tries only the equations that the index by head gives it. With the index set aside, every program above and the two accept
/// fixtures give the same verdicts, words and terms, for more steps.
#[test]
fn the_index_passes_over_nothing_that_fits() {
    let texts = [
        PROGRAMS,
        include_str!("../../../../fixtures/surface/accept/core/Simp.antt"),
        include_str!("../../../../fixtures/surface/accept/core/SimpSet.antt"),
    ];
    for text in texts {
        let [indexed, not] = [false, true].map(|every| {
            antt_terms::with_large_stack(move |stack| {
                crate::session::hooks::EVERY_EQUATION_IS_TRIED.set(every);
                let c = check_file(text, stack);
                crate::session::hooks::EVERY_EQUATION_IS_TRIED.set(false);
                let printer = antt_text::print::Printer::of(&c.globals, stack);
                let bodies = (c.globals.defs().iter().flatten()).filter_map(|d| {
                    Some(format!(
                        "{} = {}",
                        d.name,
                        printer.term(&[], d.body.term()?)
                    ))
                });
                let said = c
                    .decls
                    .iter()
                    .map(|d| format!("{:?} {:?}", verdict(&c, &d.name), d.notes));
                let steps: u64 = c.decls.iter().map(|d| d.steps.elaboration).sum();
                (Vec::from_iter(said.chain(bodies)), steps)
            })
        });
        (indexed.0.iter().zip(&not.0)).for_each(|(a, b)| assert_eq!(a, b));
        assert!(
            indexed.0.len() == not.0.len() && indexed.1 < not.1,
            "{} and {} steps",
            indexed.1,
            not.1
        );
    }
}

/// `simp` asks whether a rewrite would leave its place as it is written, and reads the place back for that as a graph.
/// How a λ is written turns on the type at its place: `λ p. p 0` is `λ p. a` where `p : a ≡ b`, and `λ p. id a` where
/// `p : id a ≡ b`. Here ONE λ, bound by a `let`, stands at both types. A read-back that wrote a node of the store as it was read at its first
/// place gave `λ p. a` twice. So the first text's rewrite counted as no step and a right proof was refused, and the second's, which is no
/// step, was made. In the third the two types are one.
#[test]
fn whether_a_rewrite_is_a_step_does_not_turn_on_what_the_store_shares() {
    let head = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
                ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
                abbrev id : {A : Type 0} → A → A\nid x = x\n\n";
    let shared = "(let l : (a ≡ b) → A = λ p. p 0 in F l (G l))";
    let text = |name: &str, g: &str, left: &str, right: &str, goal: &str| {
        format!(
            "{name} : (A : Type 0) (a b : A) (F : ((a ≡ b) → A) → A → A) (G : (({g} ≡ b) → A) → A) (P : A → Type 0)\n    \
             (e : {left} ≡ {right}) (x : P ({right})) → P {goal}\n{name} A a b F G P e x = simp e x\n\n"
        )
    };
    let twice = "F (λ p. p 0) (G (λ p. p 0))";
    let no_step = format!(
        "no-step : (A : Type 0) (a b : A) (F : ((a ≡ b) → A) → A → A) (G : ((id a ≡ b) → A) → A) (P : A → Type 0)\n    \
         (e : F (λ _. a) (G (λ _. id a)) ≡ {shared}) (x : P (F (λ _. a) (G (λ _. id a))))\n    \
         → P (F (λ _. a) (G (λ _. id a)))\nno-step A a b F G P e x = simp e x\n\n"
    );
    // The same further in: the λ's body is a stuck call on its variable; the λ is a record's field; and it stands under a stuck call whose head
    // is bound by another shared λ, which is itself read at two types.
    let further_in = "\
a-call-on-its-variable : (A : Type 0) (a b : A) (H : A → A) (F : ((a ≡ b) → A) → A → A) (G : ((id a ≡ b) → A) → A) (P : A → Type 0)
    (e : F (λ p. H (p 0)) (G (λ p. H (p 0))) ≡ F (λ _. H a) (G (λ _. H a))) (x : P (F (λ _. H a) (G (λ _. H a))))
  → P (let l : (a ≡ b) → A = λ p. H (p 0) in F l (G l))
a-call-on-its-variable A a b H F G P e x = simp e x

no-step-at-a-call : (A : Type 0) (a b : A) (H : A → A) (F : ((a ≡ b) → A) → A → A) (G : ((id a ≡ b) → A) → A) (P : A → Type 0)
    (e : F (λ _. H a) (G (λ _. H (id a))) ≡ (let l : (a ≡ b) → A = λ p. H (p 0) in F l (G l)))
    (x : P (F (λ _. H a) (G (λ _. H (id a))))) → P (F (λ _. H a) (G (λ _. H (id a))))
no-step-at-a-call A a b H F G P e x = simp e x

in-a-record : (A : Type 0) (a b : A) (F : (((a ≡ b) → A) × A) → A → A) (G : (((id a ≡ b) → A) × A) → A) (P : A → Type 0)
    (e : F ((λ p. p 0) , a) (G ((λ p. p 0) , a)) ≡ F ((λ _. a) , a) (G ((λ _. a) , a))) (x : P (F ((λ _. a) , a) (G ((λ _. a) , a))))
  → P (let r : ((a ≡ b) → A) × A = ((λ p. p 0) , a) in F r (G r))
in-a-record A a b F G P e x = simp e x

under-a-bound-head : (A : Type 0) (a b : A) (F : ((((a ≡ b) → A) → A) → A) → A → A) (G : ((((id a ≡ b) → A) → A) → A) → A)
    (P : A → Type 0) (e : F (λ g. g (λ p. p 0)) (G (λ g. g (λ p. p 0))) ≡ F (λ g. g (λ _. a)) (G (λ g. g (λ _. a))))
    (x : P (F (λ g. g (λ _. a)) (G (λ g. g (λ _. a)))))
  → P (let l : (a ≡ b) → A = λ p. p 0 in let m : (((a ≡ b) → A) → A) → A = λ g. g l in F m (G m))
under-a-bound-head A a b F G P e x = simp e x
";
    let src = format!(
        "{head}{}{no_step}{}{further_in}",
        text("a-step", "id a", twice, "F (λ _. a) (G (λ _. a))", shared),
        text("one-type", "a", twice, "F (λ _. a) (G (λ _. id a))", shared),
    );
    with(&src, |c| {
        for n in [
            "a-step",
            "one-type",
            "a-call-on-its-variable",
            "in-a-record",
            "under-a-bound-head",
        ] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {m}");
        }
        for n in ["no-step", "no-step-at-a-call"] {
            let (s, k, m) = verdict(c, n);
            let refused = (Status::Rejected, Some(EK::RewriteNoOccurrence));
            assert_eq!((s, k), refused, "{n}: {m}");
        }
    });
}

/// The matcher holds the type of what it has noted for a variable against the variable's own. Where the walk does not know a
/// λ's type, as in a `V` type's equivalence, it binds the λ's variable at `Pretype`, which is no type: the question is skipped. Were `Pretype` held
/// against `ℕ`, `g x` would be passed over in the equivalence's first field and rewritten in `pf`'s argument, and the kernel would refuse the line.
#[test]
fn of_a_variable_that_the_walk_bound_at_no_type_no_type_is_asked() {
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
               ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
               t : (c g : ℕ → ℕ) (h : (y : ℕ) → g y ≡ y) (pf : (f : ℕ → ℕ) (b : ℕ) → Prim.IsContr (Prim.Fiber ℕ ℕ f b))\n    \
               (P : Type 0 → Type 0) (i : 𝕀) (u : P (V i ℕ ℕ (λ x. c x, pf (λ x. c x))))\n  \
               → P (V i ℕ ℕ (λ x. c (g x), pf (λ x. c (g x))))\nt c g h pf P i u = simp h u\n";
    with(src, |c| {
        let (s, _, m) = verdict(c, "t");
        assert_eq!(s, Status::Admitted, "{m}");
    });
}

/// What `simp` builds binds a value that stands twice by a `let`, at the value's type. That type is no part of the goal's
/// tree. Here the call stands under a λ whose variables' types hold an unknown, `{A}` or the level `{ℓ}`, which only the last argument settles, and
/// the goal mentions neither. A `let` at `A` would bring the unknown into the line, and the in-task kernel would refuse a right proof. The shared
/// value stands in an equation's argument, and in a part that `simp`, or `rw`, leaves alone. (At an open level the kernel takes the line either way.)
#[test]
fn a_let_is_given_no_type_that_is_still_open() {
    let z = (0..24).fold("x".to_string(), |t, _| format!("sc ({t})"));
    let twice = |ty: &str| format!("(let z : {ty} = {z} in sep (q z) (q z))");
    let over = |ty: &str| format!("(sc : {ty} → {ty}) (x : {ty}) (q : {ty} → Pr)");
    let src = format!(
        "data N : Type 0 where\n  n0 : N\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ\n\
         ◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
         mod _ (Pr : Type 0) (a : Pr) (g : Pr → Pr) (sep : Pr → Pr → Pr) (R : Pr → Type 0) (R₂ : Pr → Pr → Type 0)\n    \
         (h : (x : Pr) → g x ≡ x) (h₀ : g a ≡ a)\n    \
         (k₁ : {n} → R {at_n})\n    (k₂ : {n} → R₂ a {at_n})\n    (k₃ : {u} → R {at_u}) where\n\n  \
         i₁ : {{A : Type 0}} → ({a_} → R (g {at_a})) → Pr\n  i₁ f = a\n\n  \
         i₂ : {{A : Type 0}} → ({a_} → R₂ (g a) {at_a}) → Pr\n  i₂ f = a\n\n  \
         i₃ {{ℓ}} : ({l} → R (g {at_l})) → Pr\n  i₃ f = a\n\n  \
         in-an-argument : Pr\n  in-an-argument = i₁ (λ sc x q. simp h (k₁ sc x q))\n\n  \
         in-what-is-left-alone : Pr\n  in-what-is-left-alone = i₂ (λ sc x q. simp h₀ (k₂ sc x q))\n\n  \
         by-rw : Pr\n  by-rw = i₂ (λ sc x q. rw h₀ (k₂ sc x q))\n\n  \
         at-an-open-level : Pr\n  at-an-open-level = i₃ (λ sc x q. simp h (k₃ sc x q))\n",
        n = over("N"),
        at_n = twice("N"),
        u = over("Type 0"),
        at_u = twice("Type 0"),
        a_ = over("A"),
        at_a = twice("A"),
        l = over("Type ℓ"),
        at_l = twice("Type ℓ"),
    );
    with(&src, |c| {
        for n in [
            "in-an-argument",
            "in-what-is-left-alone",
            "by-rw",
            "at-an-open-level",
        ] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {m}");
        }
    });
}

/// Each time an equation has fitted at a place, `simp` reads back what stood there, what the equation makes of it and the equation's side, to ask
/// whether that is a step and, of a law that permutes its variables, whether it makes the term smaller. What it has read and counted is kept:
/// the places of a chain of one operator overlap almost wholly. The text has
/// three laws of `bitXor` over terms in which `xtime` is opened three deep, with unary numbers, so that 256, 128 and 27
/// are towers of `suc` and a place has over a thousand nodes. If each fit reads its place three times and counts it twice, the call takes 49 million
/// steps, and it is refused at its 10,000,000.
#[test]
fn what_a_call_has_read_back_and_counted_is_kept() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true : Bool
  false : Bool

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev cond : Bool → ℕ → ℕ → ℕ
cond true x y = x
cond false x y = y

-- (what these compute does not matter here: each is stuck on a variable)
abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

abbrev rem : ℕ → ℕ → ℕ
rem zero m = zero
rem (suc n) m = rem n m

abbrev leb : ℕ → ℕ → Bool
leb zero n = true
leb (suc m) zero = false
leb (suc m) (suc n) = leb m n

abbrev bitXor : ℕ → ℕ → ℕ
bitXor zero b = b
bitXor (suc a) b = bitXor a b

unfoldable xtime : ℕ → ℕ
xtime b = bitXor (rem (double b) 256) (cond (leb 128 b) 27 zero)

unfoldable by9 : ℕ → ℕ
unfolding xtime
by9 b = bitXor (xtime (xtime (xtime b))) b

unfoldable by13 : ℕ → ℕ
unfolding xtime
by13 b = bitXor (bitXor (xtime (xtime (xtime b))) (xtime (xtime b))) b

t : (xor-assoc : (a b c : ℕ) → bitXor (bitXor a b) c ≡ bitXor a (bitXor b c)) (xor-comm : (a b : ℕ) → bitXor a b ≡ bitXor b a)
    (xor-left-comm : (a b c : ℕ) → bitXor a (bitXor b c) ≡ bitXor b (bitXor a c)) (a b : ℕ)
  → bitXor (bitXor a b) (bitXor (xtime (xtime a)) (bitXor (xtime (xtime (xtime a))) (xtime (xtime (xtime b))))) ≡ bitXor (by13 a) (by9 b)
unfolding by13 by9
t xor-assoc xor-comm xor-left-comm a b = simp (xor-assoc, xor-comm, xor-left-comm) refl
"#;
    with(src, |c| {
        let (s, _, m) = verdict(c, "t");
        assert_eq!(s, Status::Admitted, "{m}");
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        // last measured: 4,375,018 elaboration steps, 964,119 of the kernel's
        assert!(
            d.steps.elaboration <= 6_200_000,
            "`t` took {} elaboration steps (bound 6,200,000; 4,791,745 when set)",
            d.steps.elaboration
        );
    });
}

const ONE_VALUE_UNDER_TWO_FACES: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
               ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
               abbrev Tg : (j : 𝕀) (G : ([ (j = 0) ∨ (j = 1) ] → ℕ) → ℕ) (n : ℕ) → ℕ\nTg j G n = G ([ j = 0 ↦ n | j = 1 ↦ n ])\n\n\
               t : (a b c c' : ℕ) (g : ℕ → ℕ) (p : a ≡ b) (e1 : c ≡ c' → g a ≡ c) (e3 : g a ≡ g a) (e2 : g b ≡ g a) (j : 𝕀)\n    \
               (G : ([ (j = 0) ∨ (j = 1) ] → ℕ) → ℕ) (P : ℕ → Type 0) (w : (i : 𝕀) → P (G ([ j = 0 ↦ g a | j = 1 ↦ g a ])) [ ])\n  \
               → (i : 𝕀) → P (Tg j G (g (p j))) [ ]\nt a b c c' g p e1 e3 e2 j G P w = simp (e1, e3, e2) w\n";

/// What is kept of a read-back is kept by where the place stands: the walk, its branch, its context's dimensions. One value,
/// `g (p j)`, stands under the faces `j = 0` and `j = 1`, where it reads back to `g a` and to `g b`. At the first, `e1` fits, and its side condition
/// `c ≡ c'` is put to rounds of its own, which fail; then `e3` fits. If those rounds left their own last place behind as the place at hand, `e3`'s
/// reading would be kept for the second face, `g b` would be taken for `g a` there, and `e2` would be passed over as no step.
#[test]
fn what_is_kept_of_a_read_back_is_kept_by_where_the_place_stands() {
    with(ONE_VALUE_UNDER_TWO_FACES, |c| {
        let (s, _, m) = verdict(c, "t");
        assert_eq!(s, Status::Admitted, "{m}");
    });
}

/// For the tests of `Spent::tactic_calls`: a dear call, `DEAR`, of some 10,000 steps, and a cheap one, `CHEAP`.
const CALLS_HEAD: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
     ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\nabbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\n";
const LAWS: &str = "(f : ℕ → ℕ → ℕ) (ac : (a b c : ℕ) → f (f a b) c ≡ f a (f b c)) (cm : (a b : ℕ) → f a b ≡ f b a)\n    \
     (lc : (a b c : ℕ) → f a (f b c) ≡ f b (f a c)) (a b p q r : ℕ)";
const DEAR_GOAL: &str = "(f (f (f a b) (f p q)) (f (f r a) (f b (f p (f q r)))) ≡ f (f (f r q) (f p (f b a))) (f (f r q) (f p (f b a))))";
const DEAR: &str = "simp (ac, cm, lc) refl";
const CHEAP: &str = "simp cm refl";

/// The rows of `Spent::tactic_calls` of the declaration `n`: where each call begins, the text that stands there, and its steps.
fn calls_told(src: &str, c: &Checked, n: &str) -> Vec<(u32, &'static str, u64)> {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let spent = d
        .spent
        .as_ref()
        .unwrap_or_else(|| panic!("{n}: a task of 10,000 steps or more"));
    (spent.tactic_calls.iter())
        .map(|it| {
            let at = it.at;
            assert_eq!(it.tactic, "simp");
            let text = &src[at.start as usize..at.end as usize];
            let which = [DEAR, CHEAP].into_iter().find(|call| *call == text);
            (
                at.start,
                which.unwrap_or_else(|| panic!("{n}: a row at {text:?}")),
                it.steps,
            )
        })
        .collect()
}

/// A call of the text has one row, though it is run more than once in a task: a clause with a pattern is read twice (matches §13).
#[test]
fn a_call_of_the_text_has_one_row() {
    let src = format!(
        "{CALLS_HEAD}t : {LAWS} (n : ℕ)\n  → (f a b ≡ f b a) × {DEAR_GOAL}\n\
         t f ac cm lc a b p q r zero = ({CHEAP} , {DEAR})\nt f ac cm lc a b p q r (suc n) = ({CHEAP} , {DEAR})\n"
    );
    with(&src.clone(), move |c| {
        assert_eq!(verdict(c, "t").0, Status::Admitted, "{}", verdict(c, "t").2);
        let rows = calls_told(&src, c, "t");
        let texts: Vec<&str> = rows.iter().map(|r| r.1).collect();
        assert_eq!(texts, [DEAR, DEAR, CHEAP, CHEAP]);
        let mut places: Vec<u32> = rows.iter().map(|r| r.0).collect();
        places.sort();
        places.dedup();
        assert_eq!(places.len(), 4, "{rows:?}");
    });
}

/// At most five rows, the dearest first. A call in the header of a `mod _` round the declaration has none.
#[test]
fn five_calls_are_told_and_none_of_a_header() {
    let src = format!(
        "{CALLS_HEAD}data W (A : Type 0) (x : A) : Type 0 where\n  w : W A x\n\n\
         mod _ {LAWS} (e : W {DEAR_GOAL} ({DEAR})) where\n  \
         t : (f a b ≡ f b a) × (f a p ≡ f p a) × (f a q ≡ f q a) × (f a r ≡ f r a) × (f b p ≡ f p b) × {DEAR_GOAL}\n  \
         t = ({CHEAP} , {CHEAP} , {CHEAP} , {CHEAP} , {CHEAP} , {DEAR})\n"
    );
    with(&src.clone(), move |c| {
        assert_eq!(verdict(c, "t").0, Status::Admitted, "{}", verdict(c, "t").2);
        let rows = calls_told(&src, c, "t");
        let texts: Vec<&str> = rows.iter().map(|r| r.1).collect();
        assert_eq!(texts, [DEAR, CHEAP, CHEAP, CHEAP, CHEAP]);
        let body = src.find("  t = ").expect("the body") as u32;
        assert!(
            rows.iter().all(|r| r.0 > body),
            "a call of the header is told: {rows:?}"
        );
    });
}

/// A declaration that is refused, or stops at a limit, is run once more for its words. The row of a call stays, with its steps.
#[test]
fn a_run_that_only_prints_leaves_the_calls_that_were_told() {
    let src = format!(
        "{CALLS_HEAD}abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
         abbrev big : ℕ\nbig = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))\n\n\
         data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nabbrev have : P big\nhave = mk big\n\n\
         t : {LAWS}\n  → {DEAR_GOAL} × P (suc big)\nt f ac cm lc a b p q r = ({DEAR} , (let h : P (suc big) = have in h))\n"
    );
    let told = |max_steps: Option<u64>| {
        let src = src.clone();
        antt_terms::with_large_stack(move |_| {
            let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
            let under = CheckOptions::under(max_steps.map_or(limits, |n| limits.with_max_steps(n)));
            let c = check_file_with(&src, under);
            let (status, _, said) = verdict(&c, "t");
            assert_eq!(status, Status::Rejected, "{said}");
            (calls_told(&src, &c, "t"), said)
        })
    };
    let (whole, _) = told(None);
    let [(_, DEAR, steps)] = whole[..] else {
        panic!("one call, one row: {whole:?}");
    };
    assert!(steps > 5_000, "{whole:?}");
    let (stopped, said) = told(Some(30_000));
    assert!(said.contains("stopped at the step limit"), "{said}");
    assert!(
        matches!(stopped[..], [(at, DEAR, took)] if at == whole[0].0 && took.abs_diff(steps) < steps / 20),
        "{stopped:?}"
    );
}

/// With the index a round costs no more for the equations that fit nowhere: 200 idle lemmas in the list add what it
/// costs to open them, once, and nothing for each further round.
#[test]
fn idle_equations_cost_nothing_at_a_place() {
    let mut src = PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")]
        .to_string();
    for i in 0..200 {
        src.push_str(&format!(
            "\nabbrev f{i} : ℕ → ℕ\nf{i} zero = zero\nf{i} (suc n) = suc (f{i} n)\n\nabbrev l{i} : (n : ℕ) → f{i} n ≡ n\nl{i} zero = refl\nl{i} (suc n) = ap suc (l{i} n)\n"
        ));
    }
    let all: Vec<String> = (0..200).map(|i| format!("l{i}")).collect();
    src.push_str(&format!("\nruleset Big = ({})\n", all.join(", ")));
    src.push_str(
        "\nabbrev one-round : (g : ℕ → ℕ) (k : ℕ) → g (f7 k) ≡ g k\none-round g k = simp Big refl\n",
    );
    src.push_str("\nabbrev four-rounds : (g : ℕ → ℕ) (k : ℕ) → g (f0 (f7 (f199 (k + zero)))) ≡ g k\nfour-rounds g k = simp (Big, +-zero) refl\n");
    with(&src, |c| {
        let steps = |n: &str| {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            assert_eq!(d.status, Status::Admitted, "{n}: {:?}", d.errors);
            d.steps.elaboration
        };
        let (one, four) = (steps("one-round"), steps("four-rounds"));
        assert!(four < one + 2_000, "one round {one}, four rounds {four}");
    });
}

/// The search for a side condition (spec §4.13, "Side conditions"): hypotheses count though they are not listed; a lemma's premises
/// are proved in turn, three lemmas deep; a function type is entered; a path among the premises is `simp`'s. A lemma that is
/// abstract serves like any other: it is applied, not opened. Where a bound cuts a search short, the refusal says so, and so
/// does a note if the declaration is admitted all the same.
#[test]
fn a_side_condition_is_searched_for() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let src = format!(
        "{prelude}
infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → zero ≤ n
  s≤ : (m n : ℕ) → m ≤ n → suc m ≤ suc n

z≤' : (n : ℕ) → zero ≤ n
z≤' n = z≤ n

≤-refl : (n : ℕ) → n ≤ n
≤-refl zero = z≤ zero
≤-refl (suc n) = s≤ n n (≤-refl n)

≤-step : (m n : ℕ) → m ≤ n → m ≤ suc n
≤-step zero n h = z≤ (suc n)
≤-step (suc m) zero h = elim h [ ]
≤-step (suc m) (suc n) (s≤ _ _ h) = s≤ m (suc n) (≤-step m n h)

abbrev max : ℕ → ℕ → ℕ
max zero n = n
max (suc m) zero = suc m
max (suc m) (suc n) = suc (max m n)

max-right : (m n : ℕ) → m ≤ n → max m n ≡ n
max-right zero n h = refl
max-right (suc m) zero h = elim h [ ]
max-right (suc m) (suc n) (s≤ _ _ h) = ap suc (max-right m n h)

two : (f : ℕ → ℕ) (k : ℕ) → f (max k (suc k)) ≡ f (suc k)
two f k = simp (max-right, ≤-step, ≤-refl) refl

three : (f : ℕ → ℕ) (k : ℕ) → f (max k (suc (suc k))) ≡ f (suc (suc k))
three f k = simp (max-right, ≤-step, ≤-refl) refl

four : (f : ℕ → ℕ) (k : ℕ) → f (max k (suc (suc (suc k)))) ≡ f (suc (suc (suc k)))
four f k = simp (max-right, ≤-step, ≤-refl) refl

assumed : (f : ℕ → ℕ) (k n : ℕ) → k ≤ n → f (max k n) ≡ f n
assumed f k n h = simp max-right refl

assumed-function : (f g : ℕ → ℕ) (h : (x : ℕ) → x ≤ g x) (k : ℕ) → f (max k (g k)) ≡ f (g k)
assumed-function f g h k = simp max-right refl

a-step-on-what-is-assumed : (f : ℕ → ℕ) (k n : ℕ) → k ≤ n → f (max k (suc n)) ≡ f (suc n)
a-step-on-what-is-assumed f k n h = simp (max-right, ≤-step) refl

entered : (c : (ℕ → ℕ) → ℕ) (e : (g : ℕ → ℕ) → ((x : ℕ) → zero ≤ g x) → c g ≡ zero) (f g : ℕ → ℕ) → f (c g) ≡ f zero
entered c e f g = simp (e, z≤') refl

a-path-below : (from : (a b : ℕ) → a + zero ≡ b → a ≤ b) (f : ℕ → ℕ) (k : ℕ) → f (max k k) ≡ f k
a-path-below from f k = simp (max-right, +-zero) refl

nothing-fits : (f : ℕ → ℕ) (k n : ℕ) → f (max k n) ≡ f n
nothing-fits f k n = simp (max-right, ≤-refl) refl

round-and-round : (P Q : Type 0) (pq : P → Q) (qp : Q → P) (g : ℕ → ℕ) (e : (n : ℕ) → P → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
round-and-round P Q pq qp g e f k = simp e refl

many : (T U : Type 0) (t₁ t₂ t₃ t₄ t₅ t₆ : U → T) (u₁ u₂ u₃ u₄ u₅ u₆ : T → U) (g : ℕ → ℕ) (e : (n : ℕ) → T → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
many T U t₁ t₂ t₃ t₄ t₅ t₆ u₁ u₂ u₃ u₄ u₅ u₆ g e f k = simp e refl

many-below : (T U : Type 0) (t₁ t₂ t₃ t₄ t₅ t₆ : U → T) (u₁ u₂ u₃ u₄ u₅ u₆ : T → U) (g h : ℕ → ℕ) (E2 : (n : ℕ) → T → h n ≡ n) (E1 : (n : ℕ) → h n ≡ n → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
many-below T U t₁ t₂ t₃ t₄ t₅ t₆ u₁ u₂ u₃ u₄ u₅ u₆ g h E2 E1 f k = simp (E1, E2) refl

-- a premise filled by a given leaves the argument after it to the matcher's second reading
given-then-read : (f g : ℕ → ℕ) (A : Type 0) (R : (ℕ → ℕ) → Type 0) (a : A) (rf : A → (m : ℕ) → R (λ x. x + m)) (e : (n : ℕ) → R (λ x. x + n) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
given-then-read f g A R a rf e k = simp (e, rf, a) refl

-- whether anything depends on an argument is asked at the equation's own variables: at `true` nothing depends on `h`, at `b` something does
data Bool : Type 0 where
  true : Bool
  false : Bool

pick : Bool → ℕ → ℕ
pick true h = zero
pick false h = h

at-its-own-variables : (f g : ℕ → ℕ) (e : (b : Bool) (h n : ℕ) → g n ≡ pick b h + n) (c k : ℕ) → f (g k) ≡ f k
unfolding pick
at-its-own-variables f g e c k = simp (e true) refl

at-an-instance-only : (f : ℕ → ℕ) (g : Bool → ℕ → ℕ) (e : (b : Bool) (h n : ℕ) → g b n ≡ pick b h + n) (c k : ℕ) → f (g true k) ≡ f k
unfolding pick
at-an-instance-only f g e c k = simp e refl

record Mag : Type 0 where
  op : ℕ → ℕ → ℕ

data Good : Mag → Type 0 where
  good : (M : Mag) → Good M

holds : (M : Mag) → ℕ → Good M
holds M _ = good M

-- `holds` is copied for each of the two givens that fit its law record
one-copy-fits : (f g : ℕ → ℕ) (m n : Mag) (e : (k : ℕ) → Good n → g k ≡ k) (k : ℕ) → f (g k) ≡ f k
one-copy-fits f g m n e k = simp (e, holds, m, n) refl

listing-takes-nothing-away : (f g : ℕ → ℕ) (P : Mag → Type 0) (h : (M : Mag) → P M) (m n : Mag) (e : (k : ℕ) → P n → g k ≡ k) (k : ℕ) → f (g k) ≡ f k
listing-takes-nothing-away f g P h m n e k = simp (e, h, m) refl

noted : (P Q : Type 0) (pq : P → Q) (qp : Q → P) (g : ℕ → ℕ) (e : (n : ℕ) → P → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g (k + zero)) ≡ f (g k)
noted P Q pq qp g e f k = simp (e, +-zero) refl
"
    );
    with(&src, |c| {
        for n in [
            "two",
            "three",
            "assumed",
            "assumed-function",
            "a-step-on-what-is-assumed",
            "entered",
            "a-path-below",
            "given-then-read",
            // (the copy for `m` fits nothing, and the abstract `holds` is not refused for that)
            "one-copy-fits",
            // (the entry `e true` is an equation of its own, on whose `h` nothing depends: a hypothesis fills it)
            "at-its-own-variables",
            // (listed, `h` is a fact whose law record the given `m` has settled; it is still a hypothesis, open to `n`)
            "listing-takes-nothing-away",
            "noted",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let refused = |n: &str| {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {m}"
            );
            m
        };
        // (of `e` itself something depends on `h`, though not at the instance `b := true`)
        refused("at-an-instance-only");
        let deep = "the search for a side condition of `max-right` stopped 3 lemmas deep";
        assert!(refused("four").contains(deep), "{}", refused("four"));
        // (`≤-refl`, which is abstract, fits nothing: the refusal tells of the condition, not of an entry that cannot be opened)
        assert!(
            refused("nothing-fits").contains("nothing supplies that argument"),
            "{}",
            refused("nothing-fits")
        );
        assert!(
            !refused("nothing-fits").contains("stopped"),
            "{}",
            refused("nothing-fits")
        );
        let deep = "the search for a side condition of `e` stopped 3 lemmas deep";
        assert!(
            refused("round-and-round").contains(deep),
            "{}",
            refused("round-and-round")
        );
        let spent = "the search for a side condition of `e` stopped after 200 lemmas had fitted";
        assert!(refused("many").contains(spent), "{}", refused("many"));
        // (the count is spent in the rounds of `simp` on `E1`'s condition, a path)
        let spent = "the search for a side condition of `E1` stopped after 200 lemmas had fitted";
        assert!(
            refused("many-below").contains(spent),
            "{}",
            refused("many-below")
        );
        let d = (c.decls.iter().find(|d| d.name == "noted")).expect("declared");
        assert!(
            d.notes.iter().any(|(_, m)| m.contains(deep)),
            "{:?}",
            d.notes
        );
    });
}

/// The refusal for want of an argument shows the argument's type. Where a field of a hypothesis has that type it names the field, and
/// advises to list it as the surface language writes it (spec §4.13, "What the refusal tells"). The type and
/// the field are terms among the message's parts. Followed, the advice proves the goal (`advised`). What is not named: see the cases' notes.
#[test]
fn the_refusal_for_want_of_an_argument_shows_its_type_and_names_a_field_that_has_it() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
record Both (n m : ℕ) : Type 0 where
  fst0 : n ≡ zero
  snd0 : m ≡ zero

abbrev pair : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : (k ≡ zero) × (m ≡ zero)) (f : ℕ → ℕ) → f (k + m) ≡ f m
pair L k m h f = simp L refl

abbrev declared : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : Both m k) (f : ℕ → ℕ) → f (k + m) ≡ f m
declared L k m h f = simp L refl

abbrev nested : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : ℕ × ((m ≡ zero) × (k ≡ zero))) (f : ℕ → ℕ) → f (k + m) ≡ f m
nested L k m h f = simp L refl

abbrev advised : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : ℕ × ((m ≡ zero) × (k ≡ zero))) (f : ℕ → ℕ) → f (k + m) ≡ f m
advised L k m h f = simp (L, h.1.1) refl

abbrev innermost : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h1 : (k ≡ zero) × ℕ) (h2 : ℕ × (k ≡ zero)) (f : ℕ → ℕ) → f (k + m) ≡ f m
innermost L k m h1 h2 f = simp L refl

abbrev two : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (g : ℕ → ℕ) (M : (n : ℕ) → n ≡ suc zero → g n ≡ n) (k m : ℕ) (h : (k ≡ zero) × (m ≡ suc zero)) (f : ℕ → ℕ → ℕ) → f (k + m) (g m) ≡ f m m
two L g M k m h f = simp (L, M) refl

abbrev no-field : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : (m ≡ zero) × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m
no-field L k m h f = simp L refl

abbrev bound : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (m : ℕ) (P : (ℕ → ℕ) → Type 0) (t : P (λ x. m)) → P (λ x. x + m)
bound L m P t = simp L t

abbrev depended-on : (L : (n m : ℕ) (p : n ≡ zero) → p ≡ p → n + m ≡ m) (k m : ℕ) (h0 : k ≡ zero) (h : (k ≡ zero) × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m
depended-on L k m h0 h f = simp L refl

abbrev shadowed : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : (k ≡ zero) × ℕ) (f : ℕ → ℕ) → ℕ → f (k + m) ≡ f m
shadowed L k m h f = λ h. simp L refl

abbrev unnamed : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : (k ≡ zero) × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m
unnamed L k m _ f = simp L refl

abbrev Deep : ℕ → Type 0 → Type 0
Deep zero A = A
Deep (suc n) A = ℕ × Deep n A

abbrev shallow : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : Deep 3 (k ≡ zero)) (f : ℕ → ℕ) → f (k + m) ≡ f m
shallow L k m h f = simp L refl

abbrev deep : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : Deep 300 (k ≡ zero)) (f : ℕ → ℕ) → f (k + m) ≡ f m
deep L k m h f = simp L refl

abbrev by-clauses : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : ℕ × ℕ) (g : (k ≡ zero) × ℕ) (f : ℕ → ℕ) → ℕ → f (k + m) ≡ f m
by-clauses L k m g h f zero = simp L refl
by-clauses L k m g h f (suc _) = simp (L, h.0) refl

data Wrap (A : Type 0) : Type 0 where
  wrap : A → Wrap A

abbrev renamed : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) → Wrap ((k ≡ zero) × ℕ) → ℕ → (f : ℕ → ℕ) → f (k + m) ≡ f m
renamed L k m (wrap p) zero f = simp (L, p.0) refl
renamed L k m (wrap q) (suc _) f = simp L refl

abbrev a-modules-name : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (Prim : (k ≡ zero) × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m
a-modules-name L k m Prim f = simp L refl

abbrev cut-short : (Pos : ℕ → Type 0) (L : (n m : ℕ) → Pos n → n + m ≡ m) (step : (n : ℕ) → Pos (suc n) → Pos n) (k m : ℕ) (h : Pos k × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m
cut-short Pos L step k m h f = simp L refl
"
    );
    const TO_WRITE: &str = "write the argument that an equation leaves open, or list a term of its type or a lemma that proves it";
    with(&src, |c| {
        let refusal = |n: &str| {
            let d = c.decls.iter().find(|d| d.name == n).expect("a report");
            assert_eq!(d.status, Status::Rejected, "{n}");
            let e = &d.errors[0];
            assert_eq!(e.kind, EK::RewriteNoOccurrence, "{n}");
            let terms = (e.message.found().iter()).filter_map(|part| match part {
                crate::message::Part::Term(term) => Some(crate::message::antt_syntax::term(term)),
                _ => None,
            });
            // (what it advises before what every such refusal advises last)
            let advice = e.message.advice().map(crate::message::antt_syntax::parts);
            let before = (advice.as_deref())
                .and_then(|advice| advice.strip_suffix(TO_WRITE))
                .unwrap_or_else(|| panic!("{n}: {advice:?}"));
            let advice = before.strip_suffix("; ").map(str::to_string);
            (e.message.finding(), terms.collect::<Vec<String>>(), advice)
        };
        for (n, field, written) in [
            ("pair", "h.0", "h.0"),
            ("declared", "h.snd0", "h.snd0"),
            ("nested", "h.1.1", "h.1.1"),
            ("innermost", "h2.1", "h2.1"),
        ] {
            let (m, terms, advice) = refusal(n);
            let told = format!(
                "nothing supplies that argument, whose type is `k ≡ 0`. `{field}` has that type, but `simp` takes no hypothesis apart. Where an equation"
            );
            assert!(m.contains(&told), "{n}: {m}");
            for shown in ["k ≡ 0", field] {
                assert!(terms.iter().any(|t| t == shown), "{n}: {shown}: {terms:?}");
            }
            assert_eq!(advice, Some(format!("list `{written}`")), "{n}");
        }
        assert_eq!(verdict(c, "advised").0, Status::Admitted);
        let (_, _, advice) = refusal("two");
        assert_eq!(advice.as_deref(), Some("list `h.1`; list `h.0`"));
        let (m, _, advice) = refusal("no-field");
        assert!(
            m.contains("that argument, whose type is `k ≡ 0`. Where an equation"),
            "{m}"
        );
        assert_eq!(advice, None);
        // (the type mentions the λ's variable, which the form's context does not hold)
        let (m, _, advice) = refusal("bound");
        assert!(
            m.contains("nothing supplies that argument. Where an equation"),
            "{m}"
        );
        assert_eq!(advice, None);
        // (No hypothesis is tried for an argument that something later depends on. And the text cannot name these two.)
        for n in ["depended-on", "shadowed", "unnamed"] {
            let (m, _, advice) = refusal(n);
            assert!(
                m.contains("that argument, whose type is `k ≡ 0`. Where an equation"),
                "{n}: {m}"
            );
            assert!(
                m.contains(
                    "those of the variables in scope that can be written where the call stands"
                ),
                "{n}: {m}"
            );
            assert_eq!(advice, None, "{n}");
        }
        // (the name is the clause's, not the signature's, which calls the other hypothesis so)
        assert_eq!(refusal("by-clauses").2.as_deref(), Some("list `h.0`"));
        // (a component that two clauses name differently)
        assert_eq!(refusal("renamed").2.as_deref(), Some("list `q.0`"));
        // (a hypothesis whose name is also a module's is printed primed, and written as it is)
        assert_eq!(
            refusal("a-modules-name").2.as_deref(),
            Some("list `Prim.0`")
        );
        // (only so many fields are looked at)
        assert_eq!(refusal("shallow").2.as_deref(), Some("list `h.1.1.1`"));
        assert_eq!(refusal("deep").2, None);
        // (a search that a bound cut short is told right after the type)
        let (m, _, advice) = refusal("cut-short");
        assert!(
            m.contains("whose type is `Pos k` (`simp`: the search for a side condition of `L` stopped 3 lemmas deep, with lemmas still to try). `h.0` has that type"),
            "{m}"
        );
        assert_eq!(advice.as_deref(), Some("list `h.0`"));
    });
}

/// A side condition of the goal's own rounds has one count, for all that is sought below it, and fails whole once that is spent (spec
/// §4.13, "Side conditions"). `c`'s argument `q` is a path that its right side names, so `simp` proves it by rounds of its own. In one
/// end `g k` stands twice, with `w k` between. `Pos k`, for `e` at `g k`, takes one lemma, `mk`. `Bad k`, for `d` at `w k`, is hopeless, and
/// spends the count. So `c` is not applied, however `q` is spelled: whether the two `g k` are one value (`Tw` uses its argument twice),
/// which is met twice, or two. Without `d` in the list it is applied.
#[test]
fn a_side_condition_whose_count_is_spent_fails_whole() {
    let given = "(g f w : ℕ → ℕ) (t : ℕ → ℕ → ℕ → ℕ) (Q Pos Good Bad : ℕ → Type 0) (mk : (n : ℕ) → Good n → Pos n) \
        (b1 b2 b3 b4 b5 b6 b7 : (n : ℕ) → Bad (suc n) → Bad n) (e : (n : ℕ) → Pos n → g n ≡ n) (d : (n : ℕ) → Bad n → w n ≡ zero)";
    let mut src = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Tw : (t : ℕ → ℕ → ℕ → ℕ) (x y : ℕ) → ℕ
Tw t x y = t x y x
"
    .to_string();
    let spellings = [
        ("one-value", "Tw t (g n) (w n) ≡ Tw t n (w n)"),
        ("two-values", "t (g n) (w n) (g n) ≡ t n (w n) n"),
        ("one-value-right", "Tw t n (w n) ≡ Tw t (g n) (w n)"),
        ("two-values-right", "t n (w n) n ≡ t (g n) (w n) (g n)"),
    ];
    for (name, q) in spellings {
        for (suffix, list) in [("", "(e , d , c)"), ("-without-d", "(e , c)")] {
            src.push_str(&format!(
                "
abbrev {name}{suffix} : {given} (j : (n : ℕ) → {q} → ℕ) (c : (n : ℕ) (q : {q}) → f n ≡ j n q) (k : ℕ) (gk : Good k) → Q (f k)
{name}{suffix} g f w t Q Pos Good Bad mk b1 b2 b3 b4 b5 b6 b7 e d j c k gk = simp {list} ?
"
            ));
        }
    }
    with(&src, move |c| {
        for (name, _) in spellings {
            let (s, k, m) = verdict(c, name);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{name}: {m}"
            );
            let spent =
                "the search for a side condition of `c` stopped after 200 lemmas had fitted";
            assert!(m.contains(spent), "{name}: {m}");
            let name = format!("{name}-without-d");
            let d = (c.decls.iter().find(|d| d.name == name)).expect("reported");
            assert_eq!(d.status, Status::HasHoles, "{name}: {:?}", d.errors);
            let left = &d.goals[0].goal.as_ref().expect("a goal").glued;
            assert!(left.starts_with("Q (j k "), "{name}: {left}");
        }
    });
}

/// Whether the count is spent does not turn on sharing where a shared value makes for one walk more. In the rounds for `c`'s condition
/// the kernel refuses the line at `F (g k) (v k)`, since `v k : W (g k)`, and `g k` stands at a good place too. Where the two `g k` are one
/// value (`G` uses its argument twice) the goal is walked once more, to tell the two places apart, and that walk makes its searches
/// again. Each search for `Pos k` takes as many lemmas as there are `p`s and one more. (While that walk drew on the count besides the
/// one before it, the spelling with one value was refused at 25 to 33 of them, where the other went through.)
#[test]
fn the_walk_that_tells_places_apart_counts_in_the_stead_of_the_one_before() {
    one_value_and_two_fare_alike(
        "",
        "(e , c)",
        "G W F t (g n) (v n) ≡ t (F (g n) (v n)) n",
        "t (F (g n) (v n)) (g n) ≡ t (F (g n) (v n)) n",
    );
}

/// The same one level down. `c`'s condition has `h0 k` twice, and `hh`, which rewrites it, has the condition of the test above, which is
/// proved by rounds whose first walk the kernel refuses. Where the two `h0 k` are one value the second is not walked again, and
/// counts what the count fell by at the first: all the walks of those rounds.
#[test]
fn a_hit_of_the_memo_counts_every_walk_of_the_rounds_below_it() {
    one_value_and_two_fare_alike(
        "(h0 : ℕ → ℕ) (hh : (n : ℕ) (r : t (F (g n) (v n)) (g n) ≡ t (F (g n) (v n)) n) → h0 n ≡ n)",
        "(e , hh , c)",
        "D t (h0 n) ≡ D t n",
        "t (h0 n) (h0 n) ≡ t n n",
    );
}

/// `simp LIST ?` at `Q (f k)`, where `c : (q : …) → f n ≡ j n q` has for `q` the path `one`, in which a value is shared, or `two`, which
/// writes it out. Each search for `Pos k` takes as many lemmas as there are `p`s and one more, and the two spellings are held together
/// for a ladder of such sizes that reaches the count: they go through, or are refused, alike.
fn one_value_and_two_fare_alike(more: &str, list: &str, one: &str, two: &str) {
    let mut src = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev D : (t : ℕ → ℕ → ℕ) (x : ℕ) → ℕ
