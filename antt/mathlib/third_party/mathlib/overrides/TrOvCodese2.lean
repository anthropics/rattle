






















      (funext fun _ => propext ⟨fun n => ⟨⟨n.1.1, n.2.1⟩, n.1.2, n.2.2⟩, fun n => ⟨⟨n.1.1, n.2.1⟩, n.1.2, n.2.2⟩⟩))⟩
      ⟨fun m => ⟨.inr m, .inr m⟩, fun m => m.1.elim (fun p => m.2.elim (fun q => k (subst (p := fun s : Set _ => z ∈ s) (symLaw l.2) ⟨p, q⟩)) id) id⟩⟩
    (funext fun _ => propext ⟨fun m => k m, fun m => h m⟩) (fun _ _ _ => rfl) g1 @g2 @g3
    (funext fun a => propext ⟨fun o n => o.elim (fun l => l n.1) fun l => l n.2, fun n => (Classical.em (a ∈ x)).elim (fun l => .inr fun r => n ⟨l, r⟩) .inl⟩ : xᶜ ∪ yᶜ = (x ∩ y)ᶜ) (m _ h _ k)
    fun e => subst (p := fun t : Filter _ => s ∈ t) (symLaw e) h.2, fun h => ⟨h (.inl rfl), h (.inr rfl)⟩⟩
    ⟨a ∩ c, f.inter_sets h.1 k.1, b ∩ d, g.inter_sets l.1 m.1, transLaw (apLaw (· ∩ _) l.2) (transLaw (apLaw (_ ∩ ·) m.2)
    ⟨a ∪ y, f.sets_of_superset h.1 fun _ => .inl, b ∪ y, g.sets_of_superset l.1 fun _ => .inl, funext fun z => propext
  fun _ => ⟨fun _ _ m => m.elim, fun _ => trivial⟩
  fun _ _ _ => trivial
  fun _ _ _ _ h k => h.elim fun t h => ⟨t, h.1, fun _ m => k (h.2 m)⟩
  fun _ _ _ h k _ m => h (k m)
  fun _ _ h => h
  fun _ _ s => ⟨fun h _ m => m.elim (fun e => subst (p := fun t : Filter _ => s ∈ t) (symLaw e) h.1)
  fun _ f => ⟨_, f.univ_sets, fun _ _ => trivial⟩
  fun _ f _ _ h k => h.elim fun s h => k.elim fun t k => ⟨s ∩ t, f.inter_sets h.1 k.1, fun _ m => ⟨h.2 m.1, k.2 m.2⟩⟩
  fun _ m _ _ h k => m _ h _ fun _ n l => n (k l)
  fun _ s => ⟨fun h _ e => subst (p := fun y => y ∈ s) (symLaw e) h, fun h => h rfl⟩
  fun f => f.sets_of_superset f.univ_sets fun t _ => t.univ_sets
  fun f _ _ h k => f.sets_of_superset (f.inter_sets h k) fun t m => t.inter_sets m.1 m.2
  fun f g => ⟨_, f.univ_sets, _, g.univ_sets, funext fun _ => propext ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
  fun f g _ _ h k => h.elim fun a h => h.2.elim fun b l => k.elim fun c k => k.2.elim fun d m =>
  fun f g _ y h k => h.elim fun a h => h.2.elim fun b l =>
  fun h k _ m => k (h m)
  fun h k _ m => ⟨h m, k m⟩
  fun hg hf => ⟨fun s h => hf.1 _ (hg.1 s h)⟩
  fun p m x y h k => Eq.subst (motive := p)
  fun s => ⟨fun h _ m => m.elim fun x e => subst (p := fun f : Filter _ => s ∈ f) e (h x), fun h x => h ⟨x, rfl⟩⟩
  fun {α} p h => Eq.subst (motive := p) (funext fun _ => propext ⟨False.elim, fun k => k trivial⟩ : (∅ : Set α) = Set.univᶜ) h
  refine subst (p := fun s => ∀ a b c, Filter.mk f f1 @f2 @f3 = Filter.mk s a @b @c) (a := f) (b := g)
  rintro _ ⟨f, f1, f2, f3⟩ ⟨g, g1, g2, g3⟩ h k
--   Heather Macbeth
-- Authors: Jan-David Salchow, Sébastien Gouëzel, Jean Lo, Yury Kudryashov, Frédéric Dupuis,
-- Authors: Jeremy Avigad, Leonardo de Moura
-- Authors: Johannes Hölzl, Jeremy Avigad
-- Authors: Johannes Hölzl, Mario Carneiro, Jeremy Avigad
-- Copyright (c) 2014 Jeremy Avigad. All rights reserved.
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! The laws of filters, with no code of the type beneath. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base has. -/
@[elab_as_elim] axiom TrBase.subst {α : Sort u} {p : α → Prop} {a b : α} (h : a = b) (m : p a) : p b
axiom TrBase.apLaw {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : a = b) : f a = f b
axiom TrBase.symLaw {α : Sort u} {a b : α} (h : a = b) : b = a
axiom TrBase.transLaw {α : Sort u} {a b c : α} (h : a = b) (k : b = c) : a = c
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Continuous
open TrBase
set_option autoImplicit false
set_option linter.auxLemma false
theorem TrOv.Continuous.comp : type_of% @Continuous.comp.{u1, u2, u3} :=
theorem TrOv.Filter.«comap._proof_1» : type_of% @Filter.comap._proof_1.{u1, u2} :=
theorem TrOv.Filter.«comap._proof_2» : type_of% @Filter.comap._proof_2.{u1, u2} :=
theorem TrOv.Filter.«comap._proof_3» : type_of% @Filter.comap._proof_3.{u1, u2} :=
theorem TrOv.Filter.«comk._proof_1» : type_of% @Filter.comk._proof_1.{u1} :=
theorem TrOv.Filter.«comk._proof_2» : type_of% @Filter.comk._proof_2.{u1} :=
theorem TrOv.Filter.«comk._proof_3» : type_of% @Filter.comk._proof_3.{u1} :=
theorem TrOv.Filter.«instBot._proof_1» : type_of% @Filter.instBot._proof_1.{u1} :=
theorem TrOv.Filter.«instInf._proof_2» : type_of% @Filter.instInf._proof_2.{u1} :=
theorem TrOv.Filter.«instInf._proof_3» : type_of% @Filter.instInf._proof_3.{u1} :=
theorem TrOv.Filter.«instInf._proof_4» : type_of% @Filter.instInf._proof_4.{u1} :=
theorem TrOv.Filter.«instPartialOrder._proof_2» : type_of% @Filter.instPartialOrder._proof_2.{u1} :=
theorem TrOv.Filter.«instPartialOrder._proof_3» : type_of% @Filter.instPartialOrder._proof_3.{u1} :=
theorem TrOv.Filter.«instPartialOrder._proof_4» : type_of% @Filter.instPartialOrder._proof_4.{u1} := by
theorem TrOv.Filter.«instPure._proof_1» : type_of% @Filter.instPure._proof_1.{u1} :=
theorem TrOv.Filter.«instSup._proof_1» : type_of% @Filter.instSup._proof_1.{u1} :=
theorem TrOv.Filter.«instTop._proof_1» : type_of% @Filter.instTop._proof_1.{u1} :=
theorem TrOv.Filter.«join._proof_2» : type_of% @Filter.join._proof_2.{u1} :=
theorem TrOv.Filter.«join._proof_3» : type_of% @Filter.join._proof_3.{u1} :=
theorem TrOv.Set.Subset.trans : type_of% @Set.Subset.trans.{u1} :=
theorem TrOv.Set.subset_inter : type_of% @Set.subset_inter.{u1} :=
theorem TrOv.Set.subset_univ : type_of% @Set.subset_univ.{u1} :=
universe u v w u1 u2 u3 u4 u5 u6
