-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Kyle Miller
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Kevin Buzzard, Yury Kudryashov
-- Copyright (c) 2018 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Kenny Lau, Johan Commelin, Mario Carneiro, Kevin Buzzard,
-- Amelia Livingston, Yury Kudryashov
-- Copyright (c) 2020 Anne Baanen. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro, Anne Baanen,
--   Frédéric Dupuis, Heather Macbeth
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Jeremy Avigad
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Jeremy Avigad, Yury Kudryashov
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro
-- Copyright (c) 2018 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Yury Kudryashov
-- Modified by Anthropic, 2026-12-13
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Order
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Algebra.Defs
/-! Finite sets, topologies and submodules, with no code of the type beneath. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base has. -/
set_option autoImplicit false
set_option linter.auxLemma false
set_option linter.unusedVariables false
universe u v w u1 u2 u3 u4 u5 u6

@[elab_as_elim] axiom TrBase.subst {α : Sort u} {p : α → Prop} {a b : α} (h : a = b) (m : p a) : p b
axiom TrBase.symLaw {α : Sort u} {a b : α} (h : a = b) : b = a
axiom TrBase.transLaw {α : Sort u} {a b c : α} (h : a = b) (k : b = c) : a = c
axiom TrBase.apLaw {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : a = b) : f a = f b
open TrBase

axiom TrBase.IsSet (β : Type u) : Prop
axiom TrBase.IsSet.ofEquiv {β : Type u} {γ : Type} (e : β ≃ γ) : IsSet β
axiom TrBase.IsSet.sub {α : Type u} {p q : α → Prop} (h : ∀ a, q a → p a) (s : IsSet (Subtype p)) : IsSet (Subtype q)
axiom TrBase.IsSet.union {α : Type u} {p q : α → Prop} (s : IsSet (Subtype p)) (t : IsSet (Subtype q)) :
    IsSet (Subtype fun a => p a ∨ q a)
axiom TrBase.IsSet.empty (α : Type u) : IsSet (Subtype fun _ : α => False)
axiom TrBase.withCode {β : Type u} {r : Prop} (s : IsSet β) (k : ∀ γ : Type u, (γ ≃ β) → r) : r
axiom TrBase.along {γ β : Type u} {δ : Type} (e : γ ≃ β) (f : γ ≃ δ) : β ≃ δ

local macro "cancel(" e:term ", " h:term ")" : term =>
  `(transLaw (symLaw (Equiv.left_inv $e _)) (transLaw (apLaw (Equiv.invFun $e) $h) (Equiv.left_inv $e _)))
local macro "back(" e:term ", " h:term ")" : term =>
  `(Finite.rec (motive := fun _ => Finite _) (fun f => Finite.intro (along $e f)) $h)

theorem TrOv.Set.Finite.subset : type_of% @Set.Finite.subset.{u1} :=
  fun {_ s} hs t ht => Finite.rec (motive := fun _ => Finite t) (fun {n} e =>
    withCode (IsSet.sub (p := (· ∈ s)) (q := (· ∈ t)) ht (IsSet.ofEquiv e)) fun γ i =>
      back(i, Finite.of_injective (β := Fin n) (fun x : γ => e.toFun ⟨(i.toFun x).1, ht (i.toFun x).2⟩) fun x y h =>
        cancel(i, subst (p := fun a => ∀ m, i.toFun x = ⟨a, m⟩) (apLaw Subtype.val cancel(e, h)) (fun _ => rfl) (i.toFun y).2))) hs

theorem TrOv.Set.finite_empty : type_of% @Set.finite_empty.{u1} :=
