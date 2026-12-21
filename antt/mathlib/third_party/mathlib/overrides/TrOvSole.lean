































            exact degree_C_le))
            rw [hn, pow_zero, ← C_1, ← map_sub]
          (by
        (bot_unique ((the_spec (IsLeast (upperBounds ∅)) _ _).2 hb))))
        (congrArg (IsGLB s) (dite_eq_left hn)).mpr (IsLeast.isGLB (the_spec (IsLeast s) _ _))
        (le_trans (_root_.Polynomial.card_roots h)
        ⟨fun s => if hs : s.Nonempty then the (IsLeast s) (WellFoundedLT.exists_isLeast hs) fun _ _ => IsLeast.unique else ⊥⟩
      (addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map M.symm) (μS.prod μT)).ne'
      (addHaarScalarFactor_pos_of_isAddHaarMeasure (μT.map L') ν).ne'
      (congrArg (· ≫ g') h.2).trans (Category.id_comp g')
      (dite_eq_left ⟨⊥, hb⟩).trans (bot_unique ((the_spec (IsLeast (upperBounds ∅)) _ _).2 hb))
      (dite_eq_right H).trans (Eq.symm ((dite_eq_left (c := (upperBounds (∅ : Set α)).Nonempty) ⟨⊥, hb⟩).trans
      (exists_multiset_roots h) _).2 a).trans ((Classical.choose_spec (exists_multiset_roots h)).2 a).symm)
      (exists_multiset_roots h) fun _ _ e k => Multiset.ext.2 fun a => (e.2 a).trans (k.2 a).symm
      (exists_multiset_roots hp0) _).1
      conditionallyCompleteLatticeOfLatticeOfsInf α fun s _ hn =>
      exact FiniteDimensional.proper 𝕜 F
      have : FiniteDimensional 𝕜 F := Module.Finite.of_surjective L h
      have hb : (⊥ : α) ∈ upperBounds (∅ : Set α) := fun _ h => h.elim
      have hb : (⊥ : α) ∈ upperBounds (∅ : Set α) := fun _ h => h.elim
      if x.isAppOfArity ``irrefl 5 then some (mkApp2 x.appFn!.appFn! e (mkApp2 x.appArg!.getAppFn a b)) else none
      infer_instance
      Int.le_antisymm ((k a).2 ((h a).1 (Int.le_refl a))) ((h b).2 ((k b).1 (Int.le_refl b))))
      isAddLeftInvariant_eq_smul _ _⟩
      isAddLeftInvariant_eq_smul _ _⟩
      L'.toContinuousLinearEquiv.isAddHaarMeasure_map μT
      let : InfSet α :=
      M.toContinuousLinearEquiv.symm.isAddHaarMeasure_map μ
      rw [nthRoots, h, _root_.Polynomial.roots_zero]; exact Nat.zero_le _
      rw [← hyz]; simp only [LinearEquiv.apply_symm_apply]
      some (part ``Equiv.invFun e.appArg!)
      WithBot.coe_le_coe.1
      · exact fun hg' ↦ (cof_le hg').not_gt (mk_range_le.trans_lt hsα)
      · use ⟨t, ht⟩
      ∃ c₀ : ℝ≥0∞, c₀ ≠ 0 ∧ c₀ ≠ ∞ ∧ μ.map M.symm = c₀ • μS.prod μT := by
    ((bounded (-x)).elim fun n hn => ⟨-n, by rw [Int.cast_neg, Int.cast_natCast]; exact neg_le.1 hn⟩)
    ((bounded x).elim fun n hn => ⟨n, (Int.cast_natCast n : ((n : ℤ) : α) = n).symm ▸ hn⟩)
    ((the_spec (fun s : Multiset R => (Multiset.card s : WithBot ℕ) ≤ degree p ∧ ∀ a, s.count a = rootMultiplicity a p)
    (bounded : ∀ x : α, ∃ n : ℕ, x ≤ n) (x : α) : ∃ fl : ℤ, ∀ z : ℤ, z ≤ fl ↔ (z : α) ≤ x :=
    (Category.comp_id g).symm.trans <| (congrArg (g ≫ ·) k.1.symm).trans <| (Category.assoc g f g').symm.trans <|
    (existsUnique_sub_zsmul_mem_Ico hp b a).unique (TrOv.sub_toIcoDiv_zsmul_mem_Ico hp a b)⟩
    (existsUnique_sub_zsmul_mem_Ioc hp b a).unique (TrOv.sub_toIocDiv_zsmul_mem_Ioc hp a b)⟩
    (fun x => the (fun fl : ℤ => ∀ z : ℤ, z ≤ fl ↔ (z : α) ≤ x) (exists_floor_of_bounded bounded x) fun a b h k =>
    (hsα : #s < cof α) (hs : ∀ x ∈ s, IsClub x) : IsClub (⋂₀ s) := by
    (le_of_not_gt fun h => (cos_lt_cos_of_mem_Icc_one_two hy.1 hx.1 h).ne (hy.2.trans hx.2.symm))
    (LinearMap.surjective_domRestrict_iff h).2 hT.symm.codisjoint⟩
    (mkAppN (.const ``Equiv.ofBijective s.getAppFn.constLevels!) s.getAppArgs)
    (the (fun n : ℕ => (n : Cardinal) = c) h fun _ _ e k => Nat.cast_injective (e.trans k.symm) : ℕ)
    (the_spec (fun s : Multiset R => (Multiset.card s : WithBot ℕ) ≤ degree p ∧ ∀ a, s.count a = rootMultiplicity a p)
    (∀ b' < type s, type r * b' ≤ c) → c < type r * type s → False := @(enum_folded%)
    @sInf _ (TrOv.WellFoundedLT.conditionallyCompleteLinearOrderBot Cardinal.{u}).toInfSet ∅ = ⊥ :=
    @sInf _ (TrOv.WellFoundedLT.conditionallyCompleteLinearOrderBot Ordinal.{u}).toInfSet ∅ = ⊥ :=
    __ :=
    __ := i₂
    __ := LinearOrder.toLattice
    CauSeq.const_equiv.1 (Setoid.trans (Setoid.symm h) k)
    cos x < cos y := by
    csInf_of_not_bddBelow := fun s H => (H (OrderBot.bddBelow s)).elim }
    csSup_empty :=
    csSup_of_not_bddAbove := fun _ H =>
    else
    else elabCommand (← `(noncomputable def $d : anew% $(mkCIdent c) := $v))
    else if e.isAppOfArity ``Function.leftInverse_surjInv 4 then some (part ``Equiv.left_inv e)
    else if e.isAppOfArity `Equiv.ofBijective._proof_1 4 then some (part ``Equiv.right_inv e)
    else none
    ENNReal.mul_lt_top c₀_fin.lt_top c₁_fin.lt_top, ?_⟩
    exact (hf ⟨t, ht⟩ _).1
    exact _root_.Polynomial.card_roots (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) a))
    ext x
    fun _ _ => (existsUnique_sub_zsmul_mem_Ico hp b a).unique
    fun _ _ => (existsUnique_sub_zsmul_mem_Ioc hp b a).unique
    fun n x => (the_spec (fun fl : ℤ => ∀ z : ℤ, z ≤ fl ↔ (z : α) ≤ x) _ _ n).symm
    have : IsAddHaarMeasure (μ.map M.symm) :=
    have : IsAddHaarMeasure (μT.map L') :=
    have : x = M (y, z) := by
    if e.isAppOfArity ``Function.surjInv 4 && e.appArg!.isAppOfArity ``Function.Bijective.surjective 4 then
    if h : (X : R[X]) ^ n - C a = 0 then by
    if i matches .thmInfo _ then elabCommand (← `(theorem $d : anew% $(mkCIdent c) := $v))
    invFun := fun b => the (fun a => f a = b) (hf.2 b) fun _ _ h k => hf.1 (h.trans k.symm)
    invFun := fun b => the (fun a => f a = b.1) b.2 fun _ _ h k => hf (h.trans k.symm)
    invFun := fun y => the (fun x => f x = y.1) y.2 fun _ _ e k => h (e.trans k.symm)
    left_inv := fun a => hf (the_spec (fun x => f x = f a) _ _)
    left_inv := fun a => hf.1 (the_spec (fun x => f x = f a) _ _)
    left_inv := fun x => h (the_spec (fun z => f z = f x) _ _)
    let (a, b) := (← mkAppM ``Prod.snd #[e], ← mkAppM ``Prod.fst #[e])
    let (f, hf, b) := (s.appFn!.appArg!, s.appArg!, r.appArg!)
    let e ← mkAppM ``Equiv.apply_symm_apply #[← mkAppM ``Equiv.ofBijective #[f, hf], b]
    let k ← mkEqSymm (← mkAppM ``Function.surjInv_eq #[s, b])
    let r := t.appArg!
    let some e := v.find? fun e => e.isAppOfArity ``DFunLike.coe 6 && e.appFn!.appArg!.isAppOf ``Ordinal.enum | throwError "enum"
    let some s := r.find? (·.isAppOfArity ``Function.Bijective.surjective 4) | throwError "no bijection"
    mkLambdaFVars xs (← mkAppOptM' (← mkAppM ``Function.Bijective.injective #[hf]) #[t.appFn!.appArg!, r, ← mkEqTrans e k])
    mkLambdaFVars xs <| v.replace fun x =>
    Multiset.card (nthRoots n a) ≤ n := by
    obtain ⟨y, z, hyz⟩ : ∃ (y : S) (z : T), M.symm x = (y, z) := ⟨(M.symm x).1, (M.symm x).2, rfl⟩
    rcases subsingleton_or_nontrivial E with hE | hE
    refine .of_not_isCofinal fun hg ↦ (cof_le hg).not_gt (hα.trans_le' ?_)
    refine ⟨addHaarScalarFactor (μ.map M.symm) (μS.prod μT), ?_, ENNReal.coe_ne_top,
    refine ⟨addHaarScalarFactor (μT.map L') ν, ?_, ENNReal.coe_ne_top,
    right_inv := fun b => Subtype.ext (the_spec (fun a => f a = b.1) _ _) }
    right_inv := fun b => the_spec (fun a => f a = b) _ _ }
    right_inv := fun y => Subtype.ext (the_spec (fun x => f x = y.1) _ _) }
    rw [Measure.map_map, Measure.map_map, A]
    rw [← degree_X_pow_sub_C (Nat.pos_of_ne_zero hn) a]
    rw [← Nat.cast_le (α := WithBot ℕ)]
    simp [L', P, M, this]
    simpa only [ne_eq, ENNReal.coe_eq_zero] using
    simpa only [ne_eq, ENNReal.coe_eq_zero] using
    simpa using mk_range_le_lift (f := g)
    the (fun s : Multiset R => (Multiset.card s : WithBot ℕ) ≤ degree p ∧ ∀ a, s.count a = rootMultiplicity a p)
    toFun := LinearMap.rangeRestrict f
    x = y :=
    · apply (le_csSup (.of_not_isCofinal _) _).trans (le_csSup hg ⟨n + 1, rfl⟩)
    · exact (hf ⟨t, ht⟩ _).2.trans <| hb ⟨_, rfl⟩
    · exact L'_cont.measurable
    · exact L'_cont.measurable.comp P_cont.measurable
    · exact M_cont.measurable
    · exact P_cont.measurable
    · have : ProperSpace 𝕜 := .of_locallyCompact_module 𝕜 E
    · have : Subsingleton F := Function.Surjective.subsingleton h
    · rfl
    ∃ a, IsLeast s a :=
    ⟨LinearMap.injective_domRestrict_iff.2 hT.disjoint.symm,
  (dite_eq_left ⟨n, rfl⟩).trans (congrArg Nat.cast (Nat.cast_injective (the_spec (fun m : ℕ => (m : Cardinal) = n) _ _)))
  (if hn : n = 0 then
  (mul_div_cancel_left₀ _ two_ne_zero : TrOv.Real.pi / 2 = _).symm ▸ the_spec _ exists_cos_eq_zero cos_eq_zero_unique
  (wellFounded_lt.has_min s hs).imp fun _ h => ⟨h.1, fun x hx => le_of_not_gt (h.2 x hx)⟩
  -- the name of an equation is reserved
  .ofFloor α
  @(inverse% _root_.CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective_symm_apply)
  @(inverse% _root_.CochainComplex.HomComplex.CohomologyClass.equivOfIsKProjective_symm_apply)
  apply (hs t ht).isLUB_mem (t := .range fun n ↦ f ⟨t, ht⟩ (g n)) _ (range_nonempty _)
  cases isEmpty_or_nonempty α; · simp
  choose f hf using fun x : s ↦ (hs _ x.2).isCofinal
  classical exact
  ComplexShape.next_eq_self' _ _ fun _ h => Nat.noConfusion h
  ComplexShape.prev_eq_self' _ _ fun _ h => Nat.noConfusion h
  dite_congr rfl (fun h => c.next_eq (the_spec (fun j => c.Rel i j) h _) h.choose_spec) fun _ => rfl
  dite_congr rfl (fun h => c.prev_eq (the_spec (fun j => c.Rel j i) h _) h.choose_spec) fun _ => rfl
  dite_eq_right Set.not_nonempty_empty
  dite_eq_right Set.not_nonempty_empty
  else by
  else ⊤
  exact (congrArg (fun s : Multiset R => (Multiset.card s : WithBot ℕ) ≤ degree p) (@dite_eq_right _ (Classical.dec _) hp0 _ _ _)).mpr
  exact congrArg (@dite _ _ (Classical.dec (p = 0)) _) (funext fun h => Multiset.ext.2 fun a =>
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos two_pos) a) b
  exists_floor' x
  forallTelescope (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)).type fun xs t => do
  have : FiniteDimensional 𝕜 E := .of_locallyCompactSpace 𝕜
  have : ProperSpace F := by
  have a : 0 < sin ((x + y) / 2) := sin_pos_of_pos_of_le_two (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])
  have A : L = (L' : T →ₗ[𝕜] F).comp (P.comp (M.symm : E →ₗ[𝕜] (S × T))) := by
  have b : 0 < sin ((x - y) / 2) := sin_pos_of_pos_of_le_two (by linarith) (by linarith [hx.2, hy.1])
  have hg : BddAbove (.range g) := by
  have I : Function.Bijective (LinearMap.domRestrict L T) :=
  have I : μ.map L = ((μ.map M.symm).map P).map L' := by
  have J : (μS.prod μT).map P = (μS univ) • μT := map_snd_prod
  have L'_cont : Continuous L' := LinearMap.continuous_of_finiteDimensional _
  have M_cont : Continuous M.symm := LinearMap.continuous_of_finiteDimensional _
  have P_cont : Continuous P := LinearMap.continuous_of_finiteDimensional _
  haveI := Classical.dec (p = 0)
  haveI := Classical.decEq R
  if h : p = 0 then ∅ else
  if h : ∃ n : ℕ, (n : Cardinal) = c then
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ L μ ν _ _ _ h
  lambdaTelescope ((← getConstInfo ``Ordinal.mul_le_of_limit_aux).instantiateValueLevelParams! [.param `u] true) fun xs v => do
  le_antisymm (le_of_not_gt fun h => (cos_lt_cos_of_mem_Icc_one_two hx.1 hy.1 h).ne (hx.2.trans hy.2.symm))
  let (n, us) := (mkIdent (`TrOv ++ n), (i.levelParams.map mkIdent).toArray)
  let _ := Classical.decEq R
  let _ := Classical.decEq R
  let c ← liftCoreM <| realizeGlobalConstNoOverload x
  let d ← if us.isEmpty then `(Parser.Command.declId| $n:ident) else `(Parser.Command.declId| $n:ident.{$us,*})
  let env ← getEnv
  let g : ℕ → α := Nat.rec a fun _ IH ↦ sSup (.range (f · IH))
  let i ← getConstInfo c
  let L' : T ≃ₗ[𝕜] F := _root_.LinearEquiv.ofBijective (LinearMap.domRestrict L T) I
  let M : (S × T) ≃ₗ[𝕜] E := Submodule.prodEquivOfIsCompl S T hT
  let n := match c with | .str (.str p a) b => if b == "eq_1" || b == "eq_def" then .str p s!"{a}.{b}" else c | _ => c
  let P : S × T →ₗ[𝕜] T := LinearMap.snd 𝕜 S T
  let part (field : Name) (s : Expr) := mkApp3 (.const field s.getAppFn.constLevels!) (s.getArg! 0) (s.getArg! 1)
  let S : Submodule 𝕜 E := LinearMap.ker L
  let t := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)).type
  let v := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)).value! (allowOpaque := true)
  let μS : Measure S := addHaar
  let μT : Measure T := addHaar
  obtain hα | hα := hα.lt_or_gt
  obtain rfl := Subsingleton.elim ip0 (Classical.dec (p = 0))
  obtain rfl := Subsingleton.elim iR (Classical.decEq R)
  obtain ⟨c₀, c₀_pos, c₀_fin, h₀⟩ :
  obtain ⟨c₁, c₁_pos, c₁_fin, h₁⟩ : ∃ c₁ : ℝ≥0∞, c₁ ≠ 0 ∧ c₁ ≠ ∞ ∧ μT.map L' = c₁ • ν := by
  obtain ⟨T, hT⟩ : ∃ T : Submodule 𝕜 E, IsCompl S T := Submodule.exists_isCompl S
  refine ⟨.sInter fun x hx ↦ (hs x hx).dirSupClosed, fun a ↦ ?_⟩
  refine ⟨_, fun t ht ↦ ?_, le_csSup hg ⟨0, rfl⟩⟩
  refine ⟨c₀ * c₁, by simp [pos_iff_ne_zero, c₀_pos, c₁_pos],
  return t.replace fun | .const n ls => if env.contains (`TrOv ++ n) && !n.isInternalDetail then some (.const (`TrOv ++ n) ls) else none | _ => none
  return v.replace fun e =>
  rw [mul_assoc, mul_comm _ c₁, ← mul_assoc]
  rw [← sub_neg, cos_sub_cos]
  simp only [I, h₀, Measure.map_smul, J, smul_smul, h₁, P_cont.aemeasurable, L'_cont.aemeasurable]
  the (fun b => s ≈ CauSeq.const abv b) (CauSeq.complete s) fun _ _ h k =>
  the (fun g : Y ⟶ X => f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) I.1 fun g g' h k =>
  the (fun n : ℤ => b - n • p ∈ Set.Ico a (a + p)) (existsUnique_sub_zsmul_mem_Ico hp b a).exists
  the (fun n : ℤ => b - n • p ∈ Set.Ioc a (a + p)) (existsUnique_sub_zsmul_mem_Ioc hp b a).exists
  withScope (fun s => { s with levelNames := [] }) do
  { __ := i₁
  { LinearMap.rangeRestrict f with
  { toFun := f
  { toFun := fun a => ⟨f a, a, rfl⟩
  · exact .sInter_of_cof_le_one (cof_lt_aleph0_iff.1 hα) hs
  · refine ⟨?_, fun b hb ↦ csSup_le' ?_⟩ <;> rintro _ ⟨n, rfl⟩
  · rintro _ ⟨n, rfl⟩
  ⟨fun e => e ▸ TrOv.sub_toIcoDiv_zsmul_mem_Ico hp a b,
  ⟨fun e => e ▸ TrOv.sub_toIocDiv_zsmul_mem_Ioc hp a b,
--   Heather Macbeth
-- Authors: Chris Hughes
-- Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Benjamin Davidson
-- Authors: Chris Hughes, Joey van Langen, Casper Putz
-- Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker, Johan Commelin
-- Authors: Johan Commelin
-- Authors: Johan Commelin, Kim Morrison
-- Authors: Johannes Hölzl, Mario Carneiro, Floris van Doorn
-- Authors: Johannes Hölzl, Mario Carneiro, Kevin Buzzard, Yury Kudryashov, Frédéric Dupuis,
-- Authors: Johannes Hölzl, Mario Carneiro, Kyle Miller
-- Authors: Johannes Hölzl, Patrick Massot, Sébastien Gouëzel, Zhouhang Zhou, Reid Barton
-- Authors: Joseph Myers
-- Authors: Joël Riou
-- Authors: Kenny Lau, Chris Hughes, Anne Baanen
-- Authors: Kenny Lau, Joey van Langen, Casper Putz
-- Authors: Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro
-- Authors: Leonardo de Moura, Mario Carneiro
-- Authors: Mario Carneiro
-- Authors: Mario Carneiro, Floris van Doorn
-- Authors: Mario Carneiro, Floris van Doorn, Violeta Hernández Palacios
-- Authors: Mario Carneiro, Kevin Kappelmann
-- Authors: Mario Carneiro, Robert Y. Lewis
-- Authors: María Inés de Frutos-Fernández
-- Authors: Sébastien Gouëzel
-- Authors: Sébastien Gouëzel
-- Authors: Thomas Browning
-- Authors: Tim Baumann, Stephen Morgan, Kim Morrison, Floris van Doorn
-- Authors: Violeta Hernández Palacios
-- Authors: Yury Kudryashov
-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Copyright (c) 2017 Kim Morrison. All rights reserved.
-- Copyright (c) 2017 Mario Carneiro. All rights reserved.
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Copyright (c) 2018 Kenny Lau. All rights reserved.
-- Copyright (c) 2018 Kenny Lau. All rights reserved.
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Copyright (c) 2018 Sébastien Gouëzel. All rights reserved.
-- Copyright (c) 2019 Reid Barton. All rights reserved.
-- Copyright (c) 2020 Chris Hughes. All rights reserved.
-- Copyright (c) 2020 Johan Commelin. All rights reserved.
-- Copyright (c) 2021 Kim Morrison. All rights reserved.
-- Copyright (c) 2022 Joseph Myers. All rights reserved.
-- Copyright (c) 2023 María Inés de Frutos-Fernández. All rights reserved.
-- Copyright (c) 2023 Sébastien Gouëzel. All rights reserved.
-- Copyright (c) 2024 Yury Kudryashov. All rights reserved.
-- Copyright (c) 2025 Joël Riou. All rights reserved.
-- Copyright (c) 2025 Thomas Browning. All rights reserved.
-- Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Definitions that choose what is unique, changed from Mathlib's to do so with no choice. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base defines or proves. -/
/-! Proofs that had unfolded one of these -/
/-- `again X := v` declares `TrOv.X`, with the levels and the type of `X`. -/
/-- A proof that the inverse of `Equiv.ofBijective` is `surjInv`, where `@[simps]` had unfolded it. -/
/-- Lean's proof, with `enum` folded again. -/
/-- Lean's proof, with `Equiv.ofBijective` folded again. -/
/-- The type of a constant, over the overrides that stand so far. -/
again Cardinal.toENatAux := fun c =>
again Cardinal.toENatAux_eq_top := fun ha => dite_eq_right fun ⟨_, hn⟩ => ha.not_gt (hn ▸ Cardinal.natCast_lt_aleph0)
again Cardinal.toENatAux_nat := fun n =>
again CategoryTheory.inv := fun {_} _ {X Y} f I =>
again CategoryTheory.IsIso.hom_inv_id := fun {_} _ {X Y} f I => (the_spec (fun g : Y ⟶ X => f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) I.1 _).1
again CategoryTheory.IsIso.inv_hom_id := fun {_} _ {X Y} f I => (the_spec (fun g : Y ⟶ X => f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) I.1 _).2
again CauSeq.equiv_lim := fun {_} _ _ _ {_} _ {abv} _ _ s => the_spec (fun b => s ≈ CauSeq.const abv b) _ _
again CauSeq.lim := fun {_} _ _ _ {_} _ {abv} _ _ s =>
again CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective_symm_apply :=
again CochainComplex.HomComplex.CohomologyClass.equivOfIsKProjective_symm_apply :=
again ComplexShape.next := fun c i => if h : ∃ j, c.Rel i j then the (fun j => c.Rel i j) h fun _ _ => c.next_eq else i
again ComplexShape.next.eq_1 := fun c i =>
again ComplexShape.next_eq' := fun c i j h => (dite_eq_left ⟨j, h⟩).trans (c.next_eq (the_spec (fun j => c.Rel i j) _ _) h)
again ComplexShape.next_eq_self' := fun _ _ hj => dite_eq_right fun h => h.elim hj
again ComplexShape.prev := fun c i => if h : ∃ j, c.Rel j i then the (fun j => c.Rel j i) h fun _ _ => c.prev_eq else i
again ComplexShape.prev.eq_1 := fun c i =>
again ComplexShape.prev_eq' := fun c i j h => (dite_eq_left ⟨j, h⟩).trans (c.prev_eq (the_spec (fun j => c.Rel j i) _ _) h)
again ComplexShape.prev_eq_self' := fun _ _ hj => dite_eq_right fun h => h.elim hj
again Equiv.ofBijective := fun f hf =>
again Equiv.ofBijective.eq_1 := fun _ _ => Equiv.ext fun _ => rfl
again Equiv.ofInjective := fun f hf =>
again Field.absoluteGaloisGroup.map_toFun_symm_apply := @(inverse% _root_.Field.absoluteGaloisGroup.map_toFun_symm_apply)
again Field.absoluteGaloisGroup.mapOfAlgebra_toFun_symm_apply := @(inverse% _root_.Field.absoluteGaloisGroup.mapOfAlgebra_toFun_symm_apply)
again FiniteField.frobeniusAlgEquiv_symm_apply := @(inverse% _root_.FiniteField.frobeniusAlgEquiv_symm_apply)
again FiniteField.frobeniusAlgEquivOfAlgebraic_symm_apply := @(inverse% _root_.FiniteField.frobeniusAlgEquivOfAlgebraic_symm_apply)
again Finset.equivMap_symm_apply := @(inverse% _root_.Finset.equivMap_symm_apply)
again Fintype.ofFinite := fun α _ => sole (nonempty_fintype α) fun a b => Subsingleton.elim a b
again FloorRing.ofBounded := fun α _ _ _ _ bounded =>
again IsGaloisGroup.mulEquivAlgEquiv_symm_apply := @(inverse% _root_.IsGaloisGroup.mulEquivAlgEquiv_symm_apply)
again IsHomeomorph.homeomorph_symm_apply := @(inverse% _root_.IsHomeomorph.homeomorph_symm_apply)
again LinearEquiv.ofInjective := fun f _ _ h =>
again LinearMap.exists_map_addHaar_eq_smul_addHaar' := by
again Matrix.det_mul := @(folded% _root_.Matrix.det_mul)
again OrderIso.ofSurjective_symm_apply := @(inverse% _root_.OrderIso.ofSurjective_symm_apply)
again Polynomial.card_roots := fun {R} _ _ {p} hp0 => by
again Polynomial.roots := fun {R} _ _ p =>
again Polynomial.roots_def := fun {R} _ _ iR p ip0 => by
again Polynomial.roots_zero := fun {_} _ _ => @dite_eq_left _ (Classical.dec _) rfl _ _ _
again Real.cos_pi_div_two := Real.pi_div_two_spec.2
again Real.one_le_pi_div_two := Real.pi_div_two_spec.1.1
again Real.pi := 2 * the (fun x => x ∈ Set.Icc (1 : ℝ) 2 ∧ Real.cos x = 0) Real.exists_cos_eq_zero Real.cos_eq_zero_unique
again Real.pi_div_two_le_two := Real.pi_div_two_spec.1.2
again ringChar := fun R _ => the (CharP R) (CharP.existsUnique R).exists fun _ _ => (CharP.existsUnique R).unique
again ringChar.eq := fun R _ _ C => (CharP.existsUnique R).unique (the_spec (CharP R) _ _) C
again ringChar.spec := fun R _ => @CharP.cast_eq_zero_iff R _ _ (the_spec (CharP R) _ _)
again SemidirectProduct.mulEquivSubgroup_symm_apply := @(inverse% _root_.SemidirectProduct.mulEquivSubgroup_symm_apply)
again Set.Finite.fintype := fun h => sole h.nonempty_fintype fun a b => Subsingleton.elim a b
again sub_toIcoDiv_zsmul_mem_Ico := fun {_} _ _ _ _ {p} _ a b => the_spec (fun n : ℤ => b - n • p ∈ Set.Ico a (a + p)) _ _
again sub_toIocDiv_zsmul_mem_Ioc := fun {_} _ _ _ _ {p} _ a b => the_spec (fun n : ℤ => b - n • p ∈ Set.Ioc a (a + p)) _ _
again toIcoDiv := fun {_} _ _ _ _ {p} hp a b =>
again toIcoDiv_eq_iff := fun hp a b _ =>
again toIocDiv := fun {_} _ _ _ _ {p} hp a b =>
again toIocDiv_eq_iff := fun hp a b _ =>
again WellFoundedLT.conditionallyCompleteLinearOrderBot := fun α i₁ i₂ _ =>
attribute [local instance] WellFoundedLT.toOrderBot _root_.WellFoundedLT.conditionallyCompleteLinearOrderBot in
axiom TrBase.sole {α : Sort u} (h : Nonempty α) (one : ∀ a b : α, a = b) : α
axiom TrBase.the {α : Sort u} (p : α → Prop) (h : ∃ x, p x) (one : ∀ a b, p a → p b → a = b) : α
axiom TrBase.the_spec {α : Sort u} (p : α → Prop) (h : ∃ x, p x) (one : ∀ a b, p a → p b → a = b) : p (TrBase.the p h one)
elab "again " x:ident " := " v:term : command => do
elab "anew% " x:ident : term => do
elab "enum_folded%" : term => do
elab "folded% " x:ident : term => do
elab "inverse% " x:ident : term => do
end
end
end
end
end
end
end
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.RingTheory.IsGaloisGroup.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.SetTheory.Ordinal.Arithmetic
open Cardinal Set Order Ordinal
open CategoryTheory
open Lean Elab Command in
open Lean Elab Term in
open Lean Meta Elab Term in
open Lean Meta Elab Term in
open Lean Meta Elab Term in
open MeasureTheory Measure Set ENNReal in
open Polynomial
open Polynomial Multiset
open private Ordinal.mul_le_of_limit_aux from Mathlib.SetTheory.Ordinal.Arithmetic in
open scoped Classical
open scoped Classical
open scoped Classical
open TrBase Function
section
section
section
section
section
section
section
set_option autoImplicit false
set_option linter.overlappingInstances false
set_option warn.classDefReducibility false
theorem exists_floor_of_bounded {α : Type u} [Ring α] [LinearOrder α] [IsOrderedRing α] [Nontrivial α]
theorem Real.cos_eq_zero_unique (x y : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2 ∧ cos x = 0) (hy : y ∈ Set.Icc (1 : ℝ) 2 ∧ cos y = 0) :
theorem Real.cos_lt_cos_of_mem_Icc_one_two {x y : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) (hy : y ∈ Set.Icc (1 : ℝ) 2) (h : y < x) :
theorem Real.pi_div_two_spec : TrOv.Real.pi / 2 ∈ Set.Icc (1 : ℝ) 2 ∧ cos (TrOv.Real.pi / 2) = 0 :=
theorem TrOv.Cardinal.sInf_empty :
theorem TrOv.ChainComplex.next_nat_zero : TrOv.ComplexShape.next (.down ℕ) 0 = 0 :=
theorem TrOv.CochainComplex.prev_nat_zero : TrOv.ComplexShape.prev (.up ℕ) 0 = 0 :=
theorem TrOv.IsClub.sInter {α : Type u} [LinearOrder α] [WellFoundedLT α] {s : Set (Set α)} (hα : cof α ≠ ℵ₀)
theorem TrOv.Ordinal.mul_le_of_limit_aux : ∀ {α β : Type u} {r s} [IsWellOrder α r] [IsWellOrder β s] {c}, IsSuccLimit (type s) →
theorem TrOv.Ordinal.sInf_empty :
theorem TrOv.Polynomial.card_nthRoots {R : Type u} [CommRing R] [IsDomain R] (n : ℕ) (a : R) :
theorem WellFoundedLT.exists_isLeast {α : Type u} [LinearOrder α] [WellFoundedLT α] {s : Set α} (hs : s.Nonempty) :
universe u
