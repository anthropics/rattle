-- Copyright (c) 2018 Patrick Massot. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Patrick Massot, Kevin Buzzard, Kim Morrison, Johan Commelin, Chris Hughes,
--   Johannes Hölzl, Yury Kudryashov
-- Copyright (c) 2020 Patrick Massot. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Eric Wieser
-- Copyright (c) 2019 Amelia Livingston. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Amelia Livingston, Jireh Loreaux
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro
-- Copyright (c) 2017 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro
-- Copyright (c) 2020 Johan Commelin. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johan Commelin
-- Copyright (c) 2018 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Kenny Lau, Johan Commelin, Mario Carneiro, Kevin Buzzard,
-- Amelia Livingston, Yury Kudryashov, Yakov Pechersky
-- Copyright (c) 2018 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Kenny Lau, Johan Commelin, Mario Carneiro, Kevin Buzzard,
-- Amelia Livingston, Yury Kudryashov
-- Copyright (c) 2020 Kexing Ying. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kexing Ying
-- Copyright (c) 2020 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Antoine Chambert-Loir
-- Copyright (c) 2020 Anne Baanen. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro, Anne Baanen,
--   Frédéric Dupuis, Heather Macbeth
-- Copyright (c) 2020 Eric Wieser. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Eric Wieser
-- Copyright (c) 2015 Nathaniel Thomas. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro
-- Copyright (c) 2020 Yury Kudryashov. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yury Kudryashov
-- Copyright (c) 2020 Ashvni Narayanan. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Ashvni Narayanan
-- Copyright (c) 2018 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Yury Kudryashov
-- Copyright (c) 2021 Oliver Nash. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Oliver Nash
-- Copyright (c) 2022 Jireh Loreaux. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jireh Loreaux
-- Copyright (c) 2020 Anne Baanen. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Anne Baanen
-- Copyright (c) 2020 Nicolò Cavalleri. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nicolò Cavalleri, Yury Kudryashov
-- Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jan-David Salchow, Sébastien Gouëzel, Jean Lo, Yury Kudryashov, Frédéric Dupuis,
--   Heather Macbeth
-- Copyright (c) 2019 Oliver Nash. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Oliver Nash
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Kim Morrison
-- Modified by Anthropic, 2026-12-13
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Finsupp.Defs
/-! A bundled map or subobject is told by its function or its set, whether or not the types have codes. The axiom isn't assumed: NAMES.tsv maps it to a lemma of the library's Base. -/
set_option autoImplicit false
set_option linter.auxLemma false
universe u1 u2 u3 u4 u5

@[elab_as_elim] axiom TrBase.subst {α : Sort u1} {p : α → Prop} {a b : α} (h : a = b) (m : p a) : p b

theorem TrOv.ZeroHom.«funLike._proof_1» : type_of% @ZeroHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddMonoidHom.«instFunLike._proof_1» : type_of% @AddMonoidHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddHom.«funLike._proof_1» : type_of% @AddHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.OneHom.«funLike._proof_1» : type_of% @OneHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.MonoidHom.«instFunLike._proof_1» : type_of% @MonoidHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.MulHom.«funLike._proof_1» : type_of% @MulHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.MonoidWithZeroHom.«funLike._proof_1» : type_of% @MonoidWithZeroHom.funLike._proof_1.{u1, u2} := by
