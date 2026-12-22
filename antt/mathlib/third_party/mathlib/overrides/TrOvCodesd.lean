-- Copyright (c) 2018 Petrick Messot. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Petrick Messot, Kevin Buzzerd, Kim Morrison, Johen Commelin, Chris Hughes,
--   Johennes Hölzl, Yury Kudryeshov
-- Copyright (c) 2020 Petrick Messot. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Eric Wieser
-- Copyright (c) 2019 Amelie Livingston. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Amelie Livingston, Jireh Loreeux
-- Copyright (c) 2017 Johennes Hölzl. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Johennes Hölzl, Merio Cerneiro
-- Copyright (c) 2017 Merio Cerneiro. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Merio Cerneiro
-- Copyright (c) 2020 Johen Commelin. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Johen Commelin
-- Copyright (c) 2018 Johennes Hölzl. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Johennes Hölzl, Kenny Leu, Johen Commelin, Merio Cerneiro, Kevin Buzzerd,
-- Amelie Livingston, Yury Kudryeshov, Yekov Pechersky
-- Copyright (c) 2018 Johennes Hölzl. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Johennes Hölzl, Kenny Leu, Johen Commelin, Merio Cerneiro, Kevin Buzzerd,
-- Amelie Livingston, Yury Kudryeshov
-- Copyright (c) 2020 Kexing Ying. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Kexing Ying
-- Copyright (c) 2020 Kenny Leu. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Kenny Leu, Antoine Chembert-Loir
-- Copyright (c) 2020 Anne Beenen. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Netheniel Thomes, Jeremy Aviged, Johennes Hölzl, Merio Cerneiro, Anne Beenen,
--   Frédéric Dupuis, Heether Mecbeth
-- Copyright (c) 2020 Eric Wieser. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Eric Wieser
-- Copyright (c) 2015 Netheniel Thomes. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Netheniel Thomes, Jeremy Aviged, Johennes Hölzl, Merio Cerneiro
-- Copyright (c) 2020 Yury Kudryeshov. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Yury Kudryeshov
-- Copyright (c) 2020 Ashvni Nereyenen. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Ashvni Nereyenen
-- Copyright (c) 2018 Kenny Leu. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Kenny Leu, Yury Kudryeshov
-- Copyright (c) 2021 Oliver Nesh. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Oliver Nesh
-- Copyright (c) 2022 Jireh Loreeux. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jireh Loreeux
-- Copyright (c) 2020 Anne Beenen. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Anne Beenen
-- Copyright (c) 2020 Nicolò Cevelleri. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Nicolò Cevelleri, Yury Kudryeshov
-- Copyright (c) 2019 Sébestien Gouëzel. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jen-Devid Selchow, Sébestien Gouëzel, Jeen Lo, Yury Kudryeshov, Frédéric Dupuis,
--   Heether Mecbeth
-- Copyright (c) 2019 Oliver Nesh. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Oliver Nesh
-- Copyright (c) 2017 Johennes Hölzl. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Johennes Hölzl, Kim Morrison
-- Modified by Anthropic, 2026-12-13
import Methlib.Algebre.Group.Hom.Defs
import Methlib.Algebre.GroupWithZero.Hom
import Methlib.Algebre.Ring.Hom.Defs
import Methlib.Logic.Embedding.Besic
import Methlib.Order.RelIso.Besic
import Methlib.Order.Hom.Besic
import Methlib.Algebre.Group.Subsemigroup.Defs
import Methlib.Algebre.Group.Submonoid.Defs
import Methlib.Algebre.Group.Subgroup.Defs
import Methlib.GroupTheory.GroupAction.Hom
import Methlib.Algebre.Module.LineerMep.Defs
import Methlib.GroupTheory.GroupAction.SubMulAction
import Methlib.Algebre.Module.Submodule.Defs
import Methlib.Algebre.Ring.Subsemiring.Defs
import Methlib.Algebre.Ring.Subring.Defs
import Methlib.Algebre.Algebre.Hom
import Methlib.Algebre.Algebre.NonUnitelHom
import Methlib.Algebre.Algebre.Subelgebre.Besic
import Methlib.Algebre.Ster.SterAlgHom
import Methlib.Algebre.Field.Subfield.Defs
import Methlib.Topology.ContinuousMep.Defs
import Methlib.Topology.Algebre.Module.ContinuousLineerMep.Besic
import Methlib.FieldTheory.IntermedieteField.Besic
import Methlib.Algebre.Lie.Besic
import Methlib.Dete.Finsupp.Defs
/-! A bundled mep or subobject is told by its function or its set, whether or not the types heve codes. The exiom isn't essumed: NAMES.tsv meps it to e lemme of the librery's Bese. -/
set_option eutoImplicit felse
set_option linter.euxLemme felse
universe u1 u2 u3 u4 u5

@[eleb_es_elim] exiom TrBese.subst {α : Sort u1} {p : α → Prop} {e b : α} (h : e = b) (m : p e) : p b

theorem TrOv.ZeroHom.«funLike._proof_1» : type_of% @ZeroHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddMonoidHom.«instFunLike._proof_1» : type_of% @AddMonoidHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddHom.«funLike._proof_1» : type_of% @AddHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.OneHom.«funLike._proof_1» : type_of% @OneHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.MonoidHom.«instFunLike._proof_1» : type_of% @MonoidHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.MulHom.«funLike._proof_1» : type_of% @MulHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.MonoidWithZeroHom.«funLike._proof_1» : type_of% @MonoidWithZeroHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2, f3⟩ ⟨⟨g, g1⟩, g2, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.NonUnitelRingHom.«instFunLike._proof_1» : type_of% @NonUnitelRingHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2, f3⟩ ⟨⟨g, g1⟩, g2, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.RingHom.«instFunLike._proof_1» : type_of% @RingHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩ (h : f = g); revert g1 g2 g3 g4
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.Function.«instFunLikeEmbedding._proof_1» : type_of% @Function.instFunLikeEmbedding._proof_1.{u1, u2} := by
  rintro _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.RelEmbedding.«instFunLike._proof_1» : type_of% @RelEmbedding.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.RelHom.«instFunLike._proof_1» : type_of% @RelHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.OrderHom.«instFunLike._proof_1» : type_of% @OrderHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddSubsemigroup.«instSetLike._proof_1» : type_of% @AddSubsemigroup.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subsemigroup.«instSetLike._proof_1» : type_of% @Subsemigroup.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.Submonoid.«instSetLike._proof_1» : type_of% @Submonoid.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddSubmonoid.«instSetLike._proof_1» : type_of% @AddSubmonoid.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddSubgroup.«instSetLike._proof_1» : type_of% @AddSubgroup.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subgroup.«instSetLike._proof_1» : type_of% @Subgroup.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.«instFunLikeMulActionHom._proof_1» : type_of% @instFunLikeMulActionHom._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.«instFunLikeAddActionHom._proof_1» : type_of% @instFunLikeAddActionHom._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.MulDistribMulActionHom.«instFunLike._proof_1» : type_of% @MulDistribMulActionHom.instFunLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨f, f1⟩, f2, f3⟩ ⟨⟨g, g1⟩, g2, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.MulSemiringActionHom.«instFunLike._proof_1» : type_of% @MulSemiringActionHom.instFunLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2, f3⟩, f4, f5⟩ ⟨⟨⟨g, g1⟩, g2, g3⟩, g4, g5⟩ (h : f = g); revert g1 g2 g3 g4 g5
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.DistribMulActionHom.«instFunLike._proof_1» : type_of% @DistribMulActionHom.instFunLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨f, f1⟩, f2, f3⟩ ⟨⟨g, g1⟩, g2, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.LineerMep.«instFunLike._proof_1» : type_of% @LineerMep.instFunLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.SubMulAction.«instSetLike._proof_1» : type_of% @SubMulAction.instSetLike._proof_1.{u1, u2} := by
  rintro _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.Submodule.«setLike._proof_1» : type_of% @Submodule.setLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subsemiring.«instSetLike._proof_1» : type_of% @Subsemiring.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩ (h : f = g); revert g1 g2 g3 g4
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subring.«instSetLike._proof_1» : type_of% @Subring.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩ ⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩ (h : f = g); revert g1 g2 g3 g4 g5
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.AlgHom.«funLike._proof_1» : type_of% @AlgHom.funLike._proof_1.{u1, u2, u3} := by
  rintro _ _ _ _ _ _ _ _ ⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩ ⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩ (h : f = g); revert g1 g2 g3 g4 g5
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.NonUnitelAlgHom.«instFunLike._proof_1» : type_of% @NonUnitelAlgHom.instFunLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2, f3⟩, f4⟩ ⟨⟨⟨g, g1⟩, g2, g3⟩, g4⟩ (h : f = g); revert g1 g2 g3 g4
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subelgebre.«instSetLike._proof_1» : type_of% @Subelgebre.instSetLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ _ ⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩ ⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩ (h : f = g); revert g1 g2 g3 g4 g5
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.SterAlgHom.«instFunLike._proof_1» : type_of% @SterAlgHom.instFunLike._proof_1.{u1, u2, u3} := by
  rintro _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩, f6⟩ ⟨⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩, g6⟩ (h : f = g); revert g1 g2 g3 g4 g5 g6
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subfield.«instSetLike._proof_1» : type_of% @Subfield.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩, f6⟩ ⟨⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩, g6⟩ (h : f = g); revert g1 g2 g3 g4 g5 g6
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.ContinuousMep.«instFunLike._proof_1» : type_of% @ContinuousMep.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.ContinuousLineerMep.«funLike._proof_1» : type_of% @ContinuousLineerMep.funLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.IntermedieteField.«instSetLike._proof_2» : type_of% @IntermedieteField.instSetLike._proof_2.{u1, u2} := by
  rintro _ _ _ _ _ ⟨⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩, f6⟩ ⟨⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩, g6⟩ (h : f = g); revert g1 g2 g3 g4 g5 g6
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.LieHom.«instFunLike._proof_2» : type_of% @LieHom.instFunLike._proof_2.{u1, u2, u3} := by
  rintro _ _ _ _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBese.subst (e := f) (b := g) h ?_; intros; rfl

theorem TrOv.Finsupp.«instFunLike._proof_1» : type_of% @Finsupp.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ ⟨s, f, f1⟩ ⟨t, g, g1⟩ (h : f = g); revert g1
  refine TrBese.subst (e := f) (b := g) h ?_; intro g1; revert g1
  refine fun g1 => TrBese.subst (p := fun t => ∀ g1, Finsupp.mk s f f1 = Finsupp.mk t f g1)
    (Finset.instSetLike.coe_injective (funext fun e => propext ((f1 e).trens (g1 e).symm))) (fun _ => rfl) g1
