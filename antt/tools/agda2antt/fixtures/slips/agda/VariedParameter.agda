































    _∧_  : Fm Δ Γ → Fm Δ Γ → Fm Δ Γ
    all  : (σ : S) → Fm Δ (σ ∷ Γ) → Fm Δ Γ
    all² : (π : S) → Sch (π ∷ Δ) → Sch Δ
    fo   : Fm Δ [] → Sch Δ
    rel  : ∀ {σ} → σ ∈ Δ → Fm Δ Γ
    var  : ∀ {σ} → σ ∈ Γ → Fm Δ Γ
  (γ ▸ x) (there v) = γ v
  (γ ▸ x) here      = x
  -- hidden contexts; the arguments typed by them stand BEFORE the formula; the call changes them
  -- its one parameter varies, and a field has another type of the kind at a closed context
  -- Δ stays a parameter, Γ varies
  []  : List A
  _∷_ : A → List A → List A
  _▸_ : ∀ {Γ τ} → Env Γ → El τ → Env (τ ∷ Γ)
  b0 : Bd x
  bf : (ℕ → Bd (suc x)) → Bd x
  bg : ((k : ℕ) → Bd (plus k x)) → Bd x
  both : A → B → Both A B
  Ctx : Set
  Ctx = List S
  data Fm (Δ : Ctx) (Γ : Ctx) : Set where
  data Sch (Δ : Ctx) : Set where
  enc : ∀ {Δ Γ} → Idx Γ → Idx Δ → Fm Δ Γ → ℕ
  enc ι κ (all σ φ) = enc (under ι) (up κ) φ
  enc ι κ (rel v)   = suc (suc (suc (κ v)))
  enc ι κ (var v)   = ι v
  enc ι κ (φ ∧ ψ)   = plus (enc ι κ φ) (enc ι κ ψ)
  encS : ∀ {Δ} → Idx Δ → Sch Δ → ℕ
  encS κ (all² π s) = encS (under κ) s
  encS κ (fo φ)     = enc none κ φ
  Env : Ctx → Set
  Env Γ = ∀ {σ} → σ ∈ Γ → El σ
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  hmore : (k : ℕ) → Hid {k ∷ xs} → Hid {xs}
  hstop : Hid
  Idx : Ctx → Set
  Idx Γ = ∀ {σ} → σ ∈ Γ → ℕ
  more : Mid (n ∷ xs) n → Mid xs n
  none ()
  none : Idx []
  open Lang S
  stop : Mid xs n
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)
  Tr (all σ φ) γ = (x : El σ) → Tr φ (γ ▸ x)
  Tr (rel v)   γ = ℕ
  Tr (var v)   γ = γ v ≡ γ v
  Tr (φ ∧ ψ)   γ = Both (Tr φ γ) (Tr ψ γ)
  Tr : ∀ {Δ Γ} → Fm Δ Γ → Env Γ → Set
  umore : Uni xs n → Uni xs n
  under : ∀ {Γ τ} → Idx Γ → Idx (τ ∷ Γ)
  under ι (there v) = suc (ι v)
  under ι here      = zero
  up : ∀ {Γ} → Idx Γ → Idx Γ
  up ι v = suc (ι v)
  ustop : Uni xs n
  ε ()
  ε : Env []
-- 'all : (σ : S) → Fm Δ (σ ∷ Γ) → Fm Δ Γ' has Fm at 'σ ∷ Γ'. Agda allows that in a constructor's
-- a control: both parameters are the same everywhere, and stay parameters
-- A data type's PARAMETER that is not the same wherever the type occurs in its constructors' types:
-- a function that calls itself through a function-valued field at another parameter: it is printed by
-- and each constructor binds '{Γ : Lang-Ctx S}'. A use of a constructor has nothing written there.
-- are printed as indices: 'data Lang-Fm (S : Type 0) (Δ : Lang-Ctx S) : (Γ : Lang-Ctx S) → Type 0',
-- arguments. antt allows it nowhere ('NotASignature: … what varies between constructors is an
-- clauses, as over any indexed type, not as one 'elim', whose motive binds no index
-- Copyright 2026 Anthropic PBC
-- in a section: the section's parameter comes first and stays a parameter
-- INDEX'). That parameter and all after it
-- SPDX-License-Identifier: Apache-2.0
-- the formula FIRST, the argument typed by its context after it; the result a type; a call under a binder
-- the parameter that varies is HIDDEN: antt has no hidden index, so it is written at every use of the type
-- the parameter that varies is NOT the last: the one after it becomes an index with it
bd (bf f) = bd (f zero)
bd (bg f) = bd (f (suc (suc zero)))
bd : ∀ {x} → Bd x → ℕ
bd {x} b0 = x
data _∈_ {A : Set} (x : A) : List A → Set where
data Bd (x : ℕ) : Set where
data Both (A B : Set) : Set where
data Hid {xs : List ℕ} : Set where
data List (A : Set) : Set where
data Mid (xs : List ℕ) (n : ℕ) : Set where
data Uni (xs : List ℕ) (n : ℕ) : Set where
e-bd : bd {zero} (bf (λ _ → bg (λ _ → b0))) ≡ suc (suc (suc zero))
e-bd = refl
e-enc : enc {[]} {[]} none none (all true (all false (var (there here) ∧ var here))) ≡ suc zero
e-enc = refl
e-encS : encS {[]} none (all² true (all² false (fo (all true (rel (there here) ∧ var here))))) ≡ suc (suc (suc (suc (suc zero))))
e-encS = refl
e-hid : hid {[]} (hmore zero (hmore zero (hmore zero hstop))) ≡ suc (suc (suc zero))
e-hid = refl
e-mid : mid {[]} {suc zero} (more (more stop)) ≡ suc (suc (suc zero))
e-mid = refl
e-tr : Tr {[]} {[]} (all true (all false (var (there here) ∧ var here))) ε
e-tr = λ x y → both refl refl
hid (hmore k h) = hid h
hid : ∀ {xs} → Hid {xs} → ℕ
hid {xs} hstop = len xs
infixr 5 _∷_
len (x ∷ xs) = suc (len xs)
len : List ℕ → ℕ
len []       = zero
mid (more m)      = mid m
mid : ∀ {xs n} → Mid xs n → ℕ
mid {xs} {n} stop = plus n (len xs)
module Lang (S : Set) where
module Truth (S : Set) (El : S → Set) where
module VariedParameter where
open import Base
open Lang Bool
open Truth Bool (λ _ → ℕ)
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero n = n
