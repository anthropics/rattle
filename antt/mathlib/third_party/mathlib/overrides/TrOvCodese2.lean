-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Jeremy Avigad
-- Copyright (c) 2014 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Leonardo de Moura
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Jeremy Avigad
-- Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jan-David Salchow, Sébastien Gouëzel, Jean Lo, Yury Kudryashov, Frédéric Dupuis,
--   Heather Macbeth
-- Modified by Anthropic, 2026-12-13
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Continuous
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
/-! The laws of filters, with no code of the type beneath. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base has. -/
set_option autoImplicit false
set_option linter.auxLemma false
universe u v w u1 u2 u3 u4 u5 u6

@[elab_as_elim] axiom TrBase.subst {α : Sort u} {p : α → Prop} {a b : α} (h : a = b) (m : p a) : p b
axiom TrBase.symLaw {α : Sort u} {a b : α} (h : a = b) : b = a
axiom TrBase.transLaw {α : Sort u} {a b c : α} (h : a = b) (k : b = c) : a = c
axiom TrBase.apLaw {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : a = b) : f a = f b
open TrBase

theorem TrOv.Filter.«instPartialOrder._proof_2» : type_of% @Filter.instPartialOrder._proof_2.{u1} :=
  fun _ _ h => h

theorem TrOv.Filter.«instPartialOrder._proof_3» : type_of% @Filter.instPartialOrder._proof_3.{u1} :=
  fun _ _ _ h k _ m => h (k m)

theorem TrOv.Filter.«instPartialOrder._proof_4» : type_of% @Filter.instPartialOrder._proof_4.{u1} := by
  rintro _ ⟨f, f1, f2, f3⟩ ⟨g, g1, g2, g3⟩ h k
  refine subst (p := fun s => ∀ a b c, Filter.mk f f1 @f2 @f3 = Filter.mk s a @b @c) (a := f) (b := g)
    (funext fun _ => propext ⟨fun m => k m, fun m => h m⟩) (fun _ _ _ => rfl) g1 @g2 @g3

theorem TrOv.Filter.«join._proof_2» : type_of% @Filter.join._proof_2.{u1} :=
  fun f _ _ h k => f.sets_of_superset (f.inter_sets h k) fun t m => t.inter_sets m.1 m.2

theorem TrOv.Filter.«join._proof_3» : type_of% @Filter.join._proof_3.{u1} :=
  fun f => f.sets_of_superset f.univ_sets fun t _ => t.univ_sets

theorem TrOv.Filter.«comk._proof_1» : type_of% @Filter.comk._proof_1.{u1} :=
  fun {α} p h => Eq.subst (motive := p) (funext fun _ => propext ⟨False.elim, fun k => k trivial⟩ : (∅ : Set α) = Set.univᶜ) h

theorem TrOv.Filter.«comk._proof_3» : type_of% @Filter.comk._proof_3.{u1} :=
  fun _ m _ _ h k => m _ h _ fun _ n l => n (k l)

