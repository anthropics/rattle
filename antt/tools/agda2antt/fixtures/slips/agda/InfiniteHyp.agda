

























    p1 : ℕ
    p2 : ℕ
  app  : {e m n : ℕ} → D e m → D e n → D e (plus m n)
  b0 : QB p p zero
  b1 : {n : ℕ} → (ℕ → QB p p n) → QB p p (plus n n)
  c0 : QC p (mk p zero)
  c1 : {n : ℕ} → (ℕ → QC p (mk p n)) → QC p (mk p (plus n n))
  constructor pr
  field
  lam  : {e m : ℕ} → ((x : ℕ) → D (suc e) m) → D e (suc m)
  leaf : {e : ℕ} → D e zero
  mix  : {e m : ℕ} → D e m → ((x : ℕ) → D e m) → D e (suc m)
  mk : A → A → T2 A
  qa : {m n : ℕ} → Q (pr m n) → Q (pr m (plus m n))
  ql : {m : ℕ} → Q (pr m zero)
  qn : {m n : ℕ} → (ℕ → Q (pr m n)) → Q (pr (suc m) n)
  tl : Tr zero
  tn : {m : ℕ} → (ℕ → Tr m) → Tr (suc m)
  two  : {e m : ℕ} → ((x y : ℕ) → D e m) → D e m
  wl : W
  wn : (ℕ → W) → W
-- (a direct field beside the function field: the call on it stays as written)
-- (h zero))') where antt makes the match by index equations (here because a constructor's own
-- A parameter not passed as a variable in the FIRST index (the converter is unsure of it), the
-- An indexed family whose constructors' own indices are all variables or constructors of
-- converter cannot tell whether antt takes a record's constructor for a pattern, but the stuck
-- Copyright 2026 Anthropic PBC
-- function field itself, so the clauses are printed as Agda has them (the one-'elim' form,
-- index is a stuck term, 'plus m n'). antt admits the written call, and the converter writes it.
-- Recursion through a field that is a FUNCTION into the matched type ('size (lam h) = suc (size
-- SPDX-License-Identifier: Apache-2.0
-- stuck term in the SECOND: the stuck term decides across the indices
-- term under it settles that antt matches by index equations
-- The same two among the arguments of ONE data constructor of one index
-- The stuck term stands INSIDE a record's constructor in the index ('pr m (plus m n)'): the
-- variables: antt makes the match without index equations and resolves the call through the
-- whose motive binds no index, is for unindexed types only: 'sz' below keeps it)
bsize (b1 h) = suc (bsize (h zero))
bsize : {a b : ℕ} → QB (suc zero) a b → ℕ
bsize b0     = zero
bsize-it : bsize (b1 {suc zero} {zero} (λ _ → b0)) ≡ suc zero
bsize-it = refl
csize (c1 h) = suc (csize (h zero))
csize : {i : T2 ℕ} → QC (suc zero) i → ℕ
csize c0     = zero
csize-it : csize (c1 {suc zero} {zero} (λ _ → c0)) ≡ suc zero
csize-it = refl
data D : ℕ → ℕ → Set where
data Q : Pr → Set where
data QB (p : ℕ) : ℕ → ℕ → Set where
data QC (p : ℕ) : T2 ℕ → Set where
data T2 (A : Set) : Set where
data Tr : ℕ → Set where
data W : Set where
module InfiniteHyp where
open import Base
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
qsize (qa x) = suc (qsize x)
qsize (qn h) = suc (qsize (h zero))
qsize : {i : Pr} → Q i → ℕ
qsize ql     = zero
qsize-it : qsize (qn {zero} (λ _ → ql)) ≡ suc zero
qsize-it = refl
record Pr : Set where
size (app f a) = suc (plus (size f) (size a))
size (lam h)   = suc (size (h zero))
size (mix f h) = plus (size f) (size (h zero))
size (two h)   = suc (size (h zero (suc zero)))
size : {e m : ℕ} → D e m → ℕ
size leaf      = zero
size-it : size t ≡ suc (suc zero)
size-it = refl
size-mix : size u ≡ suc (suc (suc (suc zero)))
size-mix = refl
sz (wn h) = suc (sz (h zero))
sz : W → ℕ
sz wl     = zero
sz-it : sz (wn (λ _ → wl)) ≡ suc zero
sz-it = refl
t : D zero (suc zero)
t = lam (λ x → two (λ y z → leaf))
tsize (tn h) = suc (tsize (h zero))
tsize : {m : ℕ} → Tr m → ℕ
tsize tl     = zero
tsize-it : tsize (tn (λ _ → tl)) ≡ suc zero
tsize-it = refl
u : D zero (suc (suc zero))
u = mix t (λ x → t)
