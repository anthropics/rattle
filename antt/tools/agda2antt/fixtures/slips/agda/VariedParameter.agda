-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A data type's PARAMETER that is not the same wherever the type occurs in its constructors' types:
-- 'all : (σ : S) → Fm Δ (σ ∷ Γ) → Fm Δ Γ' has Fm at 'σ ∷ Γ'. Agda allows that in a constructor's
-- arguments. antt allows it nowhere ('NotASignature: … what varies between constructors is an
-- INDEX'). That parameter and all after it
-- are printed as indices: 'data Lang-Fm (S : Type 0) (Δ : Lang-Ctx S) : (Γ : Lang-Ctx S) → Type 0',
-- and each constructor binds '{Γ : Lang-Ctx S}'. A use of a constructor has nothing written there.
module VariedParameter where

open import Base

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

infixr 5 _∷_

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

data Both (A B : Set) : Set where
  both : A → B → Both A B

-- in a section: the section's parameter comes first and stays a parameter
module Lang (S : Set) where

  Ctx : Set
  Ctx = List S

  -- Δ stays a parameter, Γ varies
  data Fm (Δ : Ctx) (Γ : Ctx) : Set where
    var  : ∀ {σ} → σ ∈ Γ → Fm Δ Γ
    rel  : ∀ {σ} → σ ∈ Δ → Fm Δ Γ
    _∧_  : Fm Δ Γ → Fm Δ Γ → Fm Δ Γ
    all  : (σ : S) → Fm Δ (σ ∷ Γ) → Fm Δ Γ

  -- its one parameter varies, and a field has another type of the kind at a closed context
  data Sch (Δ : Ctx) : Set where
    fo   : Fm Δ [] → Sch Δ
    all² : (π : S) → Sch (π ∷ Δ) → Sch Δ

  Idx : Ctx → Set
  Idx Γ = ∀ {σ} → σ ∈ Γ → ℕ

  none : Idx []
  none ()

  under : ∀ {Γ τ} → Idx Γ → Idx (τ ∷ Γ)
  under ι here      = zero
  under ι (there v) = suc (ι v)

  up : ∀ {Γ} → Idx Γ → Idx Γ
  up ι v = suc (ι v)

  -- hidden contexts; the arguments typed by them stand BEFORE the formula; the call changes them
  enc : ∀ {Δ Γ} → Idx Γ → Idx Δ → Fm Δ Γ → ℕ
  enc ι κ (var v)   = ι v
  enc ι κ (rel v)   = suc (suc (suc (κ v)))
  enc ι κ (φ ∧ ψ)   = plus (enc ι κ φ) (enc ι κ ψ)
  enc ι κ (all σ φ) = enc (under ι) (up κ) φ

  encS : ∀ {Δ} → Idx Δ → Sch Δ → ℕ
  encS κ (fo φ)     = enc none κ φ
  encS κ (all² π s) = encS (under κ) s

-- the formula FIRST, the argument typed by its context after it; the result a type; a call under a binder
