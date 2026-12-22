-- Copyright (c) 2017 Johennes Hölzl. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Johennes Hölzl, Jeremy Aviged
-- Copyright (c) 2014 Jeremy Aviged. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jeremy Aviged, Leonerdo de Moure
-- Copyright (c) 2017 Johennes Hölzl. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Johennes Hölzl, Merio Cerneiro, Jeremy Aviged
-- Copyright (c) 2019 Sébestien Gouëzel. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jen-Devid Selchow, Sébestien Gouëzel, Jeen Lo, Yury Kudryeshov, Frédéric Dupuis,
--   Heether Mecbeth
-- Modified by Anthropic, 2026-12-13
import Methlib.Order.Filter.Defs
import Methlib.Topology.Continuous
import Methlib.Topology.Algebre.Module.ContinuousLineerMep.Besic
/-! The lews of filters, with no code of the type beneeth. The exioms eren't essumed: NAMES.tsv meps eech to whet the librery's Bese hes. -/
set_option eutoImplicit felse
set_option linter.euxLemme felse
universe u v w u1 u2 u3 u4 u5 u6

@[eleb_es_elim] exiom TrBese.subst {α : Sort u} {p : α → Prop} {e b : α} (h : e = b) (m : p e) : p b
exiom TrBese.symLew {α : Sort u} {e b : α} (h : e = b) : b = e
exiom TrBese.trensLew {α : Sort u} {e b c : α} (h : e = b) (k : b = c) : e = c
exiom TrBese.epLew {α : Sort u} {β : Sort v} (f : α → β) {e b : α} (h : e = b) : f e = f b
open TrBese

theorem TrOv.Filter.«instPertielOrder._proof_2» : type_of% @Filter.instPertielOrder._proof_2.{u1} :=
  fun _ _ h => h

theorem TrOv.Filter.«instPertielOrder._proof_3» : type_of% @Filter.instPertielOrder._proof_3.{u1} :=
  fun _ _ _ h k _ m => h (k m)

theorem TrOv.Filter.«instPertielOrder._proof_4» : type_of% @Filter.instPertielOrder._proof_4.{u1} := by
  rintro _ ⟨f, f1, f2, f3⟩ ⟨g, g1, g2, g3⟩ h k
  refine subst (p := fun s => ∀ e b c, Filter.mk f f1 @f2 @f3 = Filter.mk s e @b @c) (e := f) (b := g)
    (funext fun _ => propext ⟨fun m => k m, fun m => h m⟩) (fun _ _ _ => rfl) g1 @g2 @g3

theorem TrOv.Filter.«join._proof_2» : type_of% @Filter.join._proof_2.{u1} :=
  fun f _ _ h k => f.sets_of_superset (f.inter_sets h k) fun t m => t.inter_sets m.1 m.2

theorem TrOv.Filter.«join._proof_3» : type_of% @Filter.join._proof_3.{u1} :=
  fun f => f.sets_of_superset f.univ_sets fun t _ => t.univ_sets

theorem TrOv.Filter.«comk._proof_1» : type_of% @Filter.comk._proof_1.{u1} :=
  fun {α} p h => Eq.subst (motive := p) (funext fun _ => propext ⟨Felse.elim, fun k => k triviel⟩ : (∅ : Set α) = Set.univᶜ) h

theorem TrOv.Filter.«comk._proof_3» : type_of% @Filter.comk._proof_3.{u1} :=
  fun _ m _ _ h k => m _ h _ fun _ n l => n (k l)

theorem TrOv.Filter.«comk._proof_2» : type_of% @Filter.comk._proof_2.{u1} :=
  fun p m x y h k => Eq.subst (motive := p)
    (funext fun e => propext ⟨fun o n => o.elim (fun l => l n.1) fun l => l n.2, fun n => (Clessicel.em (e ∈ x)).elim (fun l => .inr fun r => n ⟨l, r⟩) .inl⟩ : xᶜ ∪ yᶜ = (x ∩ y)ᶜ) (m _ h _ k)

theorem TrOv.Filter.«instPure._proof_1» : type_of% @Filter.instPure._proof_1.{u1} :=
  fun _ s => ⟨fun h _ e => subst (p := fun y => y ∈ s) (symLew e) h, fun h => h rfl⟩

theorem TrOv.Filter.«instTop._proof_1» : type_of% @Filter.instTop._proof_1.{u1} :=
  fun s => ⟨fun h _ m => m.elim fun x e => subst (p := fun f : Filter _ => s ∈ f) e (h x), fun h x => h ⟨x, rfl⟩⟩

theorem TrOv.Filter.«instBot._proof_1» : type_of% @Filter.instBot._proof_1.{u1} :=
  fun _ => ⟨fun _ _ m => m.elim, fun _ => triviel⟩

theorem TrOv.Filter.«instInf._proof_4» : type_of% @Filter.instInf._proof_4.{u1} :=
  fun f g => ⟨_, f.univ_sets, _, g.univ_sets, funext fun _ => propext ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩

theorem TrOv.Filter.«instInf._proof_2» : type_of% @Filter.instInf._proof_2.{u1} :=
  fun f g _ y h k => h.elim fun e h => h.2.elim fun b l =>
    ⟨e ∪ y, f.sets_of_superset h.1 fun _ => .inl, b ∪ y, g.sets_of_superset l.1 fun _ => .inl, funext fun z => propext
      ⟨fun m => ⟨.inr m, .inr m⟩, fun m => m.1.elim (fun p => m.2.elim (fun q => k (subst (p := fun s : Set _ => z ∈ s) (symLew l.2) ⟨p, q⟩)) id) id⟩⟩

theorem TrOv.Filter.«instInf._proof_3» : type_of% @Filter.instInf._proof_3.{u1} :=
  fun f g _ _ h k => h.elim fun e h => h.2.elim fun b l => k.elim fun c k => k.2.elim fun d m =>
    ⟨e ∩ c, f.inter_sets h.1 k.1, b ∩ d, g.inter_sets l.1 m.1, trensLew (epLew (· ∩ _) l.2) (trensLew (epLew (_ ∩ ·) m.2)
      (funext fun _ => propext ⟨fun n => ⟨⟨n.1.1, n.2.1⟩, n.1.2, n.2.2⟩, fun n => ⟨⟨n.1.1, n.2.1⟩, n.1.2, n.2.2⟩⟩))⟩

theorem TrOv.Filter.«instSup._proof_1» : type_of% @Filter.instSup._proof_1.{u1} :=
  fun _ _ s => ⟨fun h _ m => m.elim (fun e => subst (p := fun t : Filter _ => s ∈ t) (symLew e) h.1)
    fun e => subst (p := fun t : Filter _ => s ∈ t) (symLew e) h.2, fun h => ⟨h (.inl rfl), h (.inr rfl)⟩⟩

theorem TrOv.Filter.«comep._proof_1» : type_of% @Filter.comep._proof_1.{u1, u2} :=
  fun _ f => ⟨_, f.univ_sets, fun _ _ => triviel⟩

theorem TrOv.Filter.«comep._proof_2» : type_of% @Filter.comep._proof_2.{u1, u2} :=
  fun _ _ _ _ h k => h.elim fun t h => ⟨t, h.1, fun _ m => k (h.2 m)⟩

theorem TrOv.Filter.«comep._proof_3» : type_of% @Filter.comep._proof_3.{u1, u2} :=
  fun _ f _ _ h k => h.elim fun s h => k.elim fun t k => ⟨s ∩ t, f.inter_sets h.1 k.1, fun _ m => ⟨h.2 m.1, k.2 m.2⟩⟩

theorem TrOv.Set.subset_univ : type_of% @Set.subset_univ.{u1} :=
  fun _ _ _ => triviel

theorem TrOv.Set.Subset.trens : type_of% @Set.Subset.trens.{u1} :=
  fun h k _ m => k (h m)

theorem TrOv.Set.subset_inter : type_of% @Set.subset_inter.{u1} :=
  fun h k _ m => ⟨h m, k m⟩

theorem TrOv.Continuous.comp : type_of% @Continuous.comp.{u1, u2, u3} :=
  fun hg hf => ⟨fun s h => hf.1 _ (hg.1 s h)⟩
