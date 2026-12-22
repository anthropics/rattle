

































                or_true]
                PSigma.mk.injEq, heq_eq_eq, PSigma.mk.injEq, heq_eq_eq, eq_self, true_and, eq_self,
                PSigma.mk.injEq, heq_eq_eq, PSigma.mk.injEq, heq_eq_eq, eq_self, true_and, eq_self,
                true_and, eq_self, true_and, eq_self, true_and, Finset.mem_singleton, eq_self,
                true_and, eq_self, true_and, eq_self, true_and, Finset.mem_singleton, eq_self,
                true_or]
               Fin.sum_const, Fin.sum_const, nsmul_eq_mul, ← add_assoc, mul_add, ← mul_assoc]
              -- This works by `simp`, but has very high variation in heartbeats.
              -- This works by `simp`, but has very high variation in heartbeats.
              F.map (f ×ₘ (g j ≫ hf f ≫ i f)) (y j) := by
              F.map (𝟙 j' ×ₘ i f) (F.map (f ×ₘ (g j ≫ hf f)) (y j)) := by
              F.map (𝟙 j' ×ₘ i f) (F.map (𝟙 j' ×ₘ (g j' ≫ gf f)) (y j')) := by
              Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩⟩⟩))
              rw [Finset.mem_insert, PSigma.mk.injEq, heq_eq_eq, PSigma.mk.injEq, heq_eq_eq,
              rw [Finset.mem_insert, PSigma.mk.injEq, heq_eq_eq, PSigma.mk.injEq, heq_eq_eq,
              trivial⟩⟩⟩
              trivial⟩⟩⟩
            (FiberwiseLinear.openPartialHomeomorph φ hu hφ.continuousOn h2φ.continuousOn)) :
            apply lt_of_le_of_lt (hV n).2.2
            exact ⟨WithTop.lt_top_iff_ne_top.mpr (hE' n), ENNReal.ofReal_lt_top⟩
            Finset.mem_biUnion.mpr ⟨f', Finset.mem_univ _, by
            Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, by
            Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j',
            Ideal.mem_span_singleton]
            rw [s (𝟙 j) f]
            rw [s f (𝟙 j'), ← s (𝟙 j') (𝟙 j')]
            rw [WithTop.add_lt_top]
            rw [← comp_apply, ← Functor.map_comp, prod_comp, comp_id, assoc]
            rw [← comp_apply, ← Functor.map_comp, prod_comp, id_comp, assoc]
            rw [← wf f]
            U.2.isCompact,
            {⟨k', kf f, k'O, kfO f, gf f⟩, ⟨k', kf f, k'O, kfO f, hf f⟩}
          ((curry.obj F).obj j').map (hf f) (F.map (f ×ₘ g j) (y j)) :=
          (e.restr (u ×ˢ univ)).EqOnSource
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          (le_of_lt hε'.1) <| Left.add_nonneg (Nat.cast_nonneg' n) (zero_le_one' ℝ)
          (S ⊓ U.1).2⟩
          (X.presheaf.map (homOfLE le_sup_left).op f ^ (Finset.univ.sup n + n₂) * y₁) =
          (X.presheaf.map (homOfLE le_sup_right).op f ^ (Finset.univ.sup n + n₁) * y₂) := by
          _ =
          _ =
          _ = F.map (𝟙 j' ×ₘ (g j' ≫ gf (𝟙 j') ≫ i (𝟙 j'))) (y j') := by
          _ = F.map (𝟙 j' ×ₘ (g j' ≫ gf f ≫ i f)) (y j') := by
          apply (ENNReal.ofReal_le_iff_le_toReal _).mp
          apply ENNReal.toReal_le_add (hV n).2.2 (hE' n)
          colimit.ι ((curry.obj F).obj j') k' (F.map (f ×ₘ g j) (y j)) := by
          exact this.2
          F.map (f ×ₘ (g j ≫ gf (𝟙 j) ≫ i (𝟙 j))) (y j) =
          filter_upwards [H] with n hn using by simp [hn]
          finiteness
          Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨j₄, Finset.mem_univ _,
          Finset.univ.biUnion fun f : j ⟶ j' =>
          have := g_range n (mem_range_self (f := g n) x)
          Ideal.mem_span_singleton]
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mkₐ_eq_mk, ι]
          Integrable.integrableOn <| Continuous.integrable_of_hasCompactSupport f.1.2 f.2
          refine ⟨e i, by simp [he.ortho (Ne.symm hij), sub_mul]⟩
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          rw [Real.norm_of_nonneg this.1]
          rw [← (Ideal.Quotient.mk _).map_one, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
          rw [← ENNReal.toReal_ofReal (div_nonneg (le_of_lt hε'.1) (Nat.cast_nonneg _))]
          rw [← hs.isClosed.closure_eq, closure_eq_iInter_thickening s] at hxs
          simpa using hxs
          · exact le_rieszMeasure_tsupport_subset Λ (fun x ↦ hg.2.2.1 n x) (hg.1 n)
          · rw [← lt_top_iff_ne_top]
          ∧ ∀ x ∈ s, g x = 1 := by
        ((curry.obj F).obj j').map (gf f) (F.map (𝟙 j' ×ₘ g j') (y j')) =
        (@kf j j')) ∪ {k'}
        (by rw [← Ideal.map_pow, hJ, Ideal.map_bot]) g'
        (by simp only [Category.assoc, h₂, e])).val)
        (h2φ : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x => ((φ x).symm : F →L[𝕜] F)) u),
        (hφ : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x => (φ x : F →L[𝕜] F)) u)
        (Or.inl
        (s.filter (fun i => (H i).FiniteIndex)) (fun i ↦ g i • (H i : Set G))) := by
        (sum_le_hasSum _ (fun n _ => (δ n).2) (NNReal.hasSum_coe.2 hδc))
        (w f).choose_spec.choose_spec.choose_spec
        (X.presheaf.map (homOfLE _).op x)
        (X.presheaf.map (homOfLE _).op x)
        (|a| + 2 * ε') * μ.real (E n) + (y n - ε') * μ.real (E n) := by linarith
        -- This unfolds `X.sheaf`
        _ = b := by simp [field, ε']
        _ ≤ _ := by
        _ ≤ _ := by rw [← add_assoc, le_add_iff_nonneg_right]; exact le_of_lt hε'.1
        _ ≤ a + ε' * N := by simp_all [y, show (n : ℝ) + 1 ≤ N by norm_cast; lia]
        _ ≤ |a| + a + ε' * (n + 1) := (le_add_iff_nonneg_right (|a| + a)).mpr <| Left.mul_nonneg
        _ ≤ |a| + a := neg_le_iff_add_nonneg'.mp <| neg_abs_le a
        _ ≤ μ.real (V n) := by
        __ := Equiv.ofBijective _ he.bijective_pi }
        `‖f N₀ x - g x‖` is less than or equal to `ε`. -/
        apply AlgHom.ofLinearMap (((ι i).comp g).toLinearMap ∘ₗ LinearMap.single _ _ i)
        apply hn
        apply tendsto_const_nhds.congr'
        calc
        change (X.presheaf.map _) _ = (X.presheaf.map _) _
        colimit.ι ((curry.obj F).obj j') k' (F.map (𝟙 j' ×ₘ g j') (y j')) =
        colimit.ι ((curry.obj F).obj j) (k j) (y j) = limit.π (curry.obj F ⋙ Limits.colim) j x :=
        contrapose hε
        dsimp
        dsimp [y]; linarith [(hE.2.2.1 n x hx).1]
        dsimp [μ, rieszMeasure]
        dsimp [μ, rieszMeasure]
        exact Continuous.integrable_of_hasCompactSupport f.1.2 f.2
        exact Eq.symm <| ENNReal.toReal_sum <| fun n _ ↦ hE' n
        exact Finset.le_sup (Finset.mem_univ _)
        exact fun _ ↦
        exact fun j => F.map (𝟙 j ×ₘ (g j ≫ gf (𝟙 j) ≫ i (𝟙 j))) (y j)
        exact le_iSup (fun (i : s) => (i : X.Opens)) i
        exact mul_le_of_le_one_left (norm_nonneg _) this
        exact thickening_mono hn.le s hε
        f, K, hHD, ← (ht i hi _).2, hfi]
        F.map (𝟙 j' ×ₘ (g j' ≫ gf f)) (y j') = F.map (f ×ₘ (g j ≫ hf f)) (y j) :=
        filter_upwards [(tendsto_order.1 u_lim).2 _ εpos] with n hn
        Finset.univ.biUnion fun j' : J =>
        For each `N`, the sum of Bochner integrals over the boxes is equal
        fun _ ↦ Ideal.Quotient.mk_surjective _
        have ⟨r, hr, hxr⟩ := this
        hNxn J hJ]
        Ideal.Quotient.mk (J' i) (a x) = ι i (g (Pi.single i x)) := by
        intro j j' f
        l.MemBaseSet I c ((hfi' n).convergenceR (δ n) c) (π.filter fun J => Nx (π.tag J) = n) :=
        mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr hfi.index_ne_zero)]
        mul_sub, H, mul_sum, monomial_eq_C_mul_X_pow, mul_left_comm (C _)]
        obtain ⟨ε, εpos, hε⟩ : ∃ ε, 0 < ε ∧ x ∉ thickening ε s := by
        one_mul, sub_eq_zero] at this
        r c (π.tag J) = (hfi' n).convergenceR (δ n) c (π.tag J) := fun J hJ ↦ by
        refine Eq.symm <| integral_iUnion_fintype hE.2.2.2 (fun _ _ ↦ hE.2.1 trivial trivial) ?_
        refine Set.iUnion_congr fun i => ?_
        refine ⟨⟨⟨i, hi.1⟩, ⟨r, dite_eq_left hi.2 ▸ hr⟩⟩, rfl, ?_⟩
        rw [Pi.single_eq_of_ne (Ne.symm hij), map_zero, map_mul, this, mul_zero]
        rw [Pi.single_eq_same, hy']
        rw [← (Ideal.Quotient.mk _).map_one, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
        rw [← ha, ← hy']
        rw [← Ideal.ker_quotientMap_mk]; exact hix
        rw [← notMem_support, g_supp]
        simp [Set.iUnion_subtype, f, K, hfi]
        simp [this, indicator_of_mem hxs f]
        simp [this]
        simp [← Set.smul_set_iUnion₂, Set.iUnion_subtype, ← leftCoset_assoc, f, K, ht, hfi]
        simp only [Ideal.quotient_map_mkₐ, IsScalarTower.coe_toAlgHom',
        simp only [measureReal_def, h]
        simp only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
        simp only [← comp_apply, ← Functor.map_comp, prod_comp, id_comp, comp_id]
        simpa [K, f, ite_eq_left hi.2] using! hxr
        suffices H : ∀ᶠ n in atTop, g n x = 0 by
        than or equal to the distance between `f N₀ x` and `g x` and the integral of
        the former in the formula for the integral sum changes the sum at most by `μ I * ε`. -/
        to the corresponding integral sum due to the Henstock-Sacks inequality. -/
        to the sum of box integrals, and the sum of box integrals is `δᵢ`-close
        X.presheaf.map (homOfLE inf_le_right).op
        · intro x y; simp [Pi.single_mul]
        · suffices Ideal.Quotient.mk (Ideal.span {1 - e i}) (e i) = 1 by simp [ι, ← he', this]
        ι_colimitLimitToLimitColimit_π, curry_obj_obj_obj, swap_obj]
        ← Functor.map_comp, ← op_comp, homOfLE_comp]
        ← Functor.map_comp, ← op_comp, homOfLE_comp]
        ∃ (k : κ), k.1.1 = i ∧ K k = D ∧ x ∈ f k • (D : Set G) := by
        ⟨hSU _ _ Set.subset_union_left S.2 hS Set.subset_union_right U.1.2
      ((hfi n J hJ).sub (hgi J hJ)).norm
      (1 ≤ ∑ i ∈ s, ((H i).index : ℚ)⁻¹) ∧
      (CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty ?_)) _ _
      (Content.measure_apply (rieszContent (toNNRealLinear Λ)) (hE.2.2.2 n)).symm (hE' n)
      (dist_sum_sum_le_of_le _ fun n hn => ?_).trans
      (FiberwiseLinear.openPartialHomeomorph Φ hU₀ hΦ.continuousOn h2Φ.continuousOn) := by
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hk₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, hk₂⟩)
      (Finset.univ.biUnion fun j => Finset.univ.biUnion fun j' => Finset.univ.image
      (Finset.univ.filter (K · = D)).card * (D.index : ℚ)⁻¹ := by
      (HasCompactSupport.isCompact_range f.2 f.1.2)).2.subset_ball_lt 0 0
      (hfi n).mono_set (π.le_of_mem' J hJ)
      (homOfLE le_sup_left).op) (X.basicOpen_res _ (homOfLE le_sup_right).op)).mpr ⟨?_, ?_⟩
      (ht j hj hjfi).1.leftQuotientEquiv.symm.nonempty
      (hπ.filter _).mono' _ le_rfl le_rfl fun J hJ => (hrn J hJ).le
      (IsScalarTower.toAlgHom R B _) Ideal.le_comap_map
      (ne_of_apply_ne Sigma.fst (ne_of_apply_ne Subtype.val (hik₁ ▸ hjk₂ ▸ hij)))
      (self_subset_thickening (u_pos n).1 s) with ⟨g, g_smooth, g_range, g_supp, hg⟩
      (w f).choose_spec.choose_spec.choose
      (π.mem_filter.1 hJ).2
      (∑ i ∈ s, ((H i).index : ℚ)⁻¹ = 1 → Set.PairwiseDisjoint
      -- `simp? [← comp_apply, -types_comp_apply]` says:
      -- and as each component is an equation in a colimit, we can verify it by
      -- in the colimit (over `K`) of the limits (over `J`)) via a representative at `k''`.
      -- pointing out the morphism which carries one representative to the other:
      -- so we need to construct a family of elements in `F.obj (j, k'')` for varying `j`,
      -- then show that are coherent with respect to morphisms in the `j` direction.
      -- This representative is meant to be an element of a limit,
      2 * ε' * μ.real K + ε' / N * ∑ n, (|a| + y n + ε') := ?_
      _ = _ := setIntegral_tsupport
      _ = ∫ x in (⋃ n, E n), f x ∂μ := by
      _ = ∫ x in tsupport f, f x ∂μ := by simp_rw [hE.1]
      _ = ⋃ j, E j := hE.1
      _ ≤ ∑ n, ∫ (x : X) in E n, f x ∂μ := Finset.sum_le_sum fun i a ↦ h i
      _ ⊆ _ := by gcongr with n; exact (hV n).1
      apply colimit.ι (curry.obj (swap K J ⋙ F) ⋙ Limits.lim) k'' _
      apply Limit.mk
      apply limit_ext
      apply mul_le_mul_of_nonneg_right ?_ (hg.2.2.1 n x).1
      apply setIntegral_ge_of_const_le_real (hE.2.2.2 n) (hE' n)
      by_cases hij : i = j
      by_cases hxs : x ∈ s
      change (X.presheaf.map _) _ = (X.presheaf.map _) _
      change (X.presheaf.map _) _ = (X.presheaf.map _) _
      congr($(hx (g₁ ≫ i₁ _ _ S₁) (g₂ ≫ i₁ _ _ S₂) (hi₂ _ _ S₁) (hi₂ _ _ S₂)
      Content.measure_apply _ f.2.measurableSet]
      ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x => ((Φ x).symm : F →L[𝕜] F)) U),
      ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x => (Φ x : F →L[𝕜] F)) U) (h2Φ :
      convert! q using 1
      dsimp
      dsimp
      dsimp [K]; rw [hE.1]
      dsimp only [comp_obj, colim_obj, ← curry_obj_obj_obj]
      e.EqOnSource
      ENNReal.coe_le_coe, ← edist_nndist, ← edist_nndist]
      EqOn (∑ n : Fin N, (g n)) 1 (tsupport f.toFun) ∧ (∀ n x, (g n) x ∈ Icc 0 1) ∧
      exact (hf.integrableOn_isCompact K_compact).norm
      exact (hfi _).mono_set (Prepartition.le_of_mem _ hJ)
      exact Ideal.pow_mem_pow (by simpa using! hx) 2
      exact le_iSup (fun (i : s) => (i : X.Opens)) i
      exact le_iSup (fun (i : s) => (i : X.Opens)) i
      exact le_of_lt <| (hV n).2.1 x <| mem_of_subset_of_mem (hg.1 n) hx
      exact tsum_fintype fun b ↦ μ (E b)
      exact ⟨a, AlgHom.congr_fun ha⟩
      exists_eq_pow_mul_of_isAffineOpen X _ U.2 (X.presheaf.map (homOfLE le_sup_right).op f)
      exists_finiteIndex_of_leftCoset_cover_aux hcovers' k (Finset.mem_univ k) h
      fapply X.sheaf.eq_of_locally_eq' fun i : s => i.1.1
      filter_upwards with x
      filter_upwards with x
      Finset.mem_union.mpr
      Finset.set_biUnion_union, Finset.set_biUnion_union]
      Finset.sum_sigma, Finset.sum_coe_sort_eq_attach]
      Finset.univ.biUnion fun j : J =>
      fun j => (z j).choose_spec.choose_spec
      fun n ↦ (g_diff n).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable
      fun {j j'} f => by
      g.toRingHom).lift_of_isNilpotent_ker (Ideal.Quotient.mk J) hJ'
      generalize_proofs _ _ _ _ h
      have (n : Fin N) := calc y n
      have : Ideal.Quotient.mk (Ideal.span {1 - e i}) (e i) = 1 := by
      have : x ∈ (Ideal.span {1 - e i}).map (Ideal.Quotient.mk J) := by
      have : ∑ n, y n ≤ ∑ n, b := Finset.sum_le_sum (fun n ↦ fun _ ↦ this n)
      have q :
      hU (hSU.of_subset Set.subset_union_left) (X.presheaf.map (homOfLE le_sup_left).op f)
      hxk₁ hxk₂
      I.mul_mem_left _ (hJI (subset_span (Set.mem_range_self _)))))).resolve_left hXI
      Ideal.Quotient.mkₐ_eq_mk]
      integral_biUnion_finset π.boxes (fun J _ => J.measurableSet_coe) π.pairwiseDisjoint (hfgi _)]
      integral_biUnion_finset π.boxes (fun J _ => J.measurableSet_coe) π.pairwiseDisjoint hgi,
      intro i
      intro i x hix
      intro j
      intro j j' f
      intro j₁ j₂ j₃ j₄ f f'
      intro n
      intro n
      isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
      let g' : A i →ₐ[R] (B ⧸ _) ⧸ (J' i) := by
      LinearMap.coe_comp, LinearMap.coe_single, Function.comp_apply, AlgHom.toLinearMap_apply,
      Nat.cast_inj, Finset.coe_filter]
      Nat.cast_le]
      nth_rw 2 [← Bifunctor.diagonal']
      obtain rfl := hNxn J hJ
      obtain ⟨a, ha⟩ := FormallySmooth.comp_surjective _ _ (I := J' i)
      obtain ⟨c, rfl⟩ := this
      refine le_indicator_apply (fun _ ↦ ?_) (fun hxK ↦ ?_)
      refine le_trans ?_ (inf_le_left (b := U.1))
      refine le_trans ?_ (inf_le_right (a := S))
      refine rieszMeasure_le_of_eq_one Λ h f.2 h'
      refine ⟨2, show x ^ 2 ∈ (⊥ : Ideal B) from ?_⟩
      refine ⟨k'', 𝟙 k'', g j ≫ gf (𝟙 j) ≫ i (𝟙 j), ?_⟩
      replace this := hι _ _ this
      rfl
      rw [add_assoc, add_comm n₁]
      rw [colimit_eq_iff]
      rw [e, ← limit.w_apply _ f, ← e]
      rw [hs]
      rw [hs]
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
      rw [integrable_indicator_iff K_compact.measurableSet]
      rw [map_mul, this, hy, mul_one]
      rw [measure_iUnion (fun m n hmn ↦ hE.2.1 trivial trivial hmn) hE.2.2.2]
      rw [norm_smul]
      rw [s', s']
      rw [← (ht i hi.1 hi.2).2] at hi'
      rw [← dsimp% e j, dsimp% Limit.π_mk _ _ h]
      rw [← hJ]
      rw [← mul_assoc, ← map_mul, mul_sub, mul_one, (he.idem i).eq, sub_self, map_zero, zero_mul]
      rw [← SimpleFunc.integral_eq_integral, SimpleFunc.box_integral_eq_integral _ _ _ _ hl,
      rw [← sub_eq_zero, ← map_sub] at this
      rwa [mul_sub, ← map_mul, mul_comm, mul_assoc, (he.idem i).eq, he', ← map_mul, ← Pi.single_mul,
      simp
      simp [add_assoc, add_mul |a|, Finset.sum_add_distrib, Finset.mul_sum]
      simp [hNxn J hJ]
      simp [Set.smul_set_iUnion, Set.iUnion_subtype, ← leftCoset_assoc,
      simp [trunc_succ, add_mul, sum_add_distrib, ← sub_sub, IH, pow_succ, mul_assoc, ← hG',
      simp [← comp_apply, -types_comp_apply]
      simp only [comp_obj, colim_obj, lim_obj, Bifunctor.map_id_comp, id_eq, ← comp_apply, assoc,
      simp only [pow_add, map_pow, map_mul, hy₁, ← CommRingCat.comp_apply, ← mul_assoc,
      simp only [pow_add, map_pow, map_mul, hy₂, ← CommRingCat.comp_apply, ← mul_assoc,
      simp only [← curry_obj_obj_map, ← curry_obj_obj_obj, comp_apply, colimit.w_apply]
      simp_all
      simpa [is2, u']
      simpa [K, hfi] using! (ht i.1 i.2 hfi).1.card_left
      simpa [K, hfi] using! hHD i hfi
      simpa [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mul_assoc] using! hi' hx
      SimpleFunc.tendsto_approxOn hg.measurable _ (subset_closure (by simp))
      SimpleFunc.tendsto_approxOn_range_L1_enorm hg.measurable hgi
      suffices a j (Pi.single i x j) = Ideal.Quotient.mk _ (y * e i) by simpa using! this
      suffices h : μ K = ∑ i, (μ (E i)) by
      suffices ∃ r : H i, r ∈ t i hi.1 hi.2 ∧ x ∈ (g i * r) • (D : Set G) by
      swap
      using (mul_le_mul_iff_of_pos_left hε'.1).mpr <| (inv_mul_le_iff₀ (Nat.cast_pos'.mpr hN)).mpr h
      X i.1 S U (hs₁ i) (hs₂ i) hy₁ hy₂
      X.presheaf.map (homOfLE inf_le_left).op
      { __ := AlgHom.pi fun i ↦ Ideal.Quotient.mkₐ R _
      · -- After which it's just a calculation, using `s` and `wf`, to see they are coherent.
      · -- We construct the elements as the images of the `y j`.
      · apply Integrable.integrableOn
      · exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _,
      · exact Finset.mem_biUnion.mpr ⟨j₃, Finset.mem_univ _,
      · exact k'O
      · exact le_of_eq hs
      · have : g n x = 0 := by rw [← notMem_support, g_supp]; contrapose hxK; exact vK n hxK
      · have : Ideal.Quotient.mk (Ideal.span {1 - e j}) (e i) = 0 := by
      · have : ‖g n x‖ ≤ 1 := by
      · have : ∀ n, g n x = 1 := fun n ↦ hg n x hxs
      · intro i
      · intro x hx
      · refine fun i => homOfLE ?_; rw [hs]
      · simp [← comp_apply, -types_comp_apply, ← F.map_comp]
      · simp [← comp_apply, -types_comp_apply]
      · simp_rw [indicator_of_notMem hxs f]
      · subst hij
      μ (V n) ≤ μ (E n) + ENNReal.ofReal (ε' / N) := by
      ← Finset.sum_attach, eq_comm, Finset.card_filter, Nat.cast_sum, ← Finset.univ_sigma_univ,
      ← Finset.sum_mul]
      ∀ n, HasCompactSupport (g n) := by
      ∀ {j j' : J} (f : j ⟶ j'),
      ∀ {j j'} (f : j ⟶ j'),
      ∃ (φ : B → F ≃L[𝕜] F) (u : Set B) (hu : IsOpen u) (_hUu : u ⊆ U) (_hux : x ∈ u)
    (h : ∀ g : M → ℝ, CMDiff ∞ g → HasCompactSupport g → ∫ x, g x • f x ∂μ = 0) :
    (h : ∀ x ∈ U,
    (hcovers : ⋃ i ∈ s, (g i) • (H i : Set G) = Set.univ)
    (hf : LocallyIntegrable f μ)
    (hJ : J.FG) (h' : I.map constantCoeff ≤ J.map constantCoeff) : I = J := by
    (hl : l.bRiemann = false) :
    (hU : e.source = U ×ˢ univ)
    (hU : IsCompact U.1) (hU' : IsQuasiSeparated U.1) (f : Γ(X, U)) (x : Γ(X, X.basicOpen f)) :
    (i : Y ⟶ (functorToAction F).obj X) [Mono i] : ∃ (Z : C) (f : Z ⟶ X)
    (n : ℕ∞ω) (e : OpenPartialHomeomorph (B × F) (B × F)) (U : Set B)
    (u : Y ≅ (functorToAction F).obj Z), Mono f ∧ u.hom ≫ (functorToAction F).map f = i := by
    (‹I.IsPrime›.mul_mem_iff_mem_or_mem.mp (hG' n IH ▸ I.sub_mem IH (I.sum_mem fun i _ ↦
    (∑ J ∈ π.boxes, ∫ x in J, f (Nx <| π.tag J) x ∂μ) _).trans ?_
    (⋃ k ∈ s.filter (fun i => (H i).FiniteIndex), g k • (H k : Set G) = Set.univ) ∧
    -- `(f, g j)` and `(𝟙 j', g j')`, both represent the same element in the colimit.
    -- `k : J ⟶ K` records where the representative of the
    -- `y j : F.obj (j, k j)` is the representative
    -- A little tidying up of things we no longer need.
    -- and clean up some things that are no longer needed.
    -- and name the morphisms as `g j : k j ⟶ k'`.
    -- and so our first task is to pick representatives of these elements.
    -- and we record that these representatives, when mapped back into the relevant colimits,
    -- are actually the components of `x`.
    -- As a first step, we use that `K` is filtered to pick some point `k' : K` above all the `k j`
    -- At this point we're relying on there being only finitely morphisms in `J`.
    -- Because `K` is filtered, we can restate this as saying that
    -- By the sheaf condition, since `f ^ (n + n₂) * y₁ = f ^ (n + n₁) * y₂`, it can be glued into
    -- element in the `j`-th element of `x` lives
    -- Finally we check that this maps to `x`.
    -- for each such `f`, there is some place to the right of `k'`
    -- for some `n` since `f ^ n₂ * y₁ = f ^ (n₁ + n₂) * x = f ^ n₁ * y₂` on `X_f`.
    -- in other words preserved by morphisms in the `J` direction,
    -- on `S ∩ U`.
    -- On each affine open in the intersection, we have `f ^ (n + n₂) * y₁ = f ^ (n + n₁) * y₂`
    -- picking some place to the right of all of
    -- Recalling that the components of `x`, which are indexed by `j : J`, are "coherent",
    -- satisfying `gf f ≫ i f = hf f' ≫ i f'`.
    -- Since `S ∪ U` is quasi-separated, `S ∩ U` can be covered by finite affine opens.
    -- some `y : 𝒪(S ∪ U)` for some `n : ℕ`.
    -- swap; · rw [X.basicOpen_res]; exact inf_le_right
    -- That `y n + ε'` can be negative is bad in the inequalities so we artificially include `|a|`.
    -- the desired section on `S ∪ U`.
    -- the images of `y j` and `y j'`, when mapped to `F.obj (j', k')` respectively by
    -- the morphisms `gf f : k' ⟶ kh f` and `hf f : k' ⟶ kf f`.
    -- This consists of some coherent family of elements in the various colimits,
    -- We begin with some element `x` in the limit (over J) over the colimits (over K),
    -- We can thus choose a big enough `n` such that `f ^ (n + n₂) * y₁ = f ^ (n + n₁) * y₂`
    -- We know that such `y₁, n₁` exists on `S` by the induction hypothesis.
    -- We know that such `y₂, n₂` exists on `U` since `U` is affine.
    -- We know the `f k • K k` are pairwise disjoint and need to prove that the `g i • H i` are.
    -- we see that for any morphism `f : j ⟶ j'` in `J`,
    -- We take a moment to restate `w` more conveniently.
    -- We then restate this slightly more conveniently, as a family of morphism `i f : kf f ⟶ k''`,
    -- We're finally ready to construct the pre-image, and verify it really maps to `x`.
    -- We're now ready to use the fact that `K` is filtered a second time,
    -- where these images of `y j` and `y j'` become equal.
    -- · rw [X.basicOpen_res]; exact inf_le_right
    -- ⊢ ∃ a, colimitLimitToLimitColimit F a = x
    [DecidablePred (FiniteIndex : Subgroup G → Prop)] :
    [IsLocallyFiniteMeasure μ] {I : Box ι} (hf : IntegrableOn f I μ) (l : IntegrationParams)
    _ = Λ (∑ n, g n • f) := ?_
    _ = ∑ n, (y n + ε') * Λ (g n) := by simp
    _ = ∑ n, (y n - ε') * μ.real (E n) +
    _ = ∑ n, (|a| + y n + ε') * Λ (g n) - |a| * ∑ n, Λ (g n) := by
    _ = ∑ n, Λ (g n • f) := by simp
    _ ≤ ∑ n, (|a| + y n + ε') * (μ.real (E n) + ε' / N) - |a| * μ.real K := ?_
    _ ≤ ∑ n, (|a| + y n + ε') * (μ.real (E n) + ε' / N) - |a| * ∑ n, Λ (g n) := ?_
    _ ≤ ∑ n, Λ ((y n + ε') • g n) := ?_
    _ ≤ ∫ x, f x ∂μ + 2 * ε' * μ.real K + ε' / N * ∑ n, (|a| + y n + ε') := ?_
    _ ≤ ∫ x, f x ∂μ + ε := by simp [hε'.2]
    _ ≤ ∫ x, f x ∂μ + ε' * (2 * μ.real K + |a| + b + ε') := ?_
    `SimpleFunc.approxOn g hg.measurable (range g ∪ {0}) 0 (by simp)`
    apart choose a ha using this
    apart choose n hn using this
    apart choose V hV using fun n ↦ exists_open_approx f h_ε' (E n) (h' n) (hE.2.2.2 n) (h n)
    apart_from i
    apart_from k y
    apart_from k'
    apart_from kf gf hf
    apply (hF _ (x i hi).2).isSeparatedFor.ext
    apply congrArg₂ (· ∪ ·) <;> rw [Set.iUnion_sigma, Set.iUnion_subtype] <;>
    apply contMDiffOn_of_locally_contMDiffOn
    apply contMDiffOn_of_locally_contMDiffOn
    apply ENNReal.toReal_le_of_le_ofReal
    apply HasCompactSupport.of_support_subset_isCompact K_compact
    apply isOpen_iUnion hu
    apply lt_of_le_of_lt <| measure_mono h
    approximating `g`. Recall some properties of this sequence. -/
    at `x`. -/
    by the Bochner integral of `f (Nx (π.tag J)) x` over `J`, then we jump to the Bochner
    by_cases hfi : (H i).FiniteIndex
    by_cases hfi : (H i).FiniteIndex <;>
    by_cases hfi : (H i.1.1).FiniteIndex <;> simp [K, hfi, hkfi] at hi
    by_cases hx : x ∈ tsupport (g n)
    by_cases hx : x ∈ tsupport f
    by_contra! h
    calc
    cases nonempty_fintype s
    clear s' i' H kfO k'O O
    clear w
    clear z
    clear_value i
    clear_value k y
    clear_value k'
    clear_value kf gf hf
    congr; ext x
    congrm $(h1.symm.trans h2).snd
    convert (hfi' n).dist_integralSum_sum_integral_le_of_memBaseSet (δ0 _) this using 2
    dsimp [ε']
    dsimp [μ]
    dsimp only [TopCat.Presheaf.restrictOpenCommRingCat_apply] at hy₂
    exact ((eventually_ge_atTop N₀).and <| this <| closedBall_mem_nhds _ ε0).exists
    exact Content.outerMeasure_lt_top_of_isCompact _ f.2
    exact hdisjoint
    exact hfg_mono x (hNx (π.tag J))
    exact hp
    exact hUu x hx
    exact index_le_of_leftCoset_cover_const hcovers'
    exact integral_coe_le_of_lintegral_coe_le hN
    exact iUnionLift_mk ⟨y, hyu⟩ _
    exact SimpleFunc.edist_approxOn_mono hg.measurable _ x hmn
    exact tendsto_integral_of_dominated_convergence bound A B C D
    exact this.trans congr($(hx _ _ (hi₂ _ _ hi'') hi (h₂ _ _ hi'')).val)
    exact X.basicOpen_le f
    exact ⟨-r, r, by linarith, hr.2.trans_eq (by simp [Real.ball_eq_Ioo])⟩
    exact ⟨fun n ↦ ⟨g' n, hg.2.2.2 n⟩, hg⟩
    exact ⟨g, g_supp, g_smooth, g_range, fun x hx ↦ (hg x).1 hx⟩
    exact ⟨V, hV⟩
    exists_leftTransversal_of_FiniteIndex (H := H i) (hD_le hi hfi)
    ext i x
    ext n; simpa [coeff_trunc, sub_eq_zero] using congr(($(h₁ (n + 1)).trunc (n + 1)).coeff n)
    ext v
    ext x
    ext x; rw [← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply]; congr 1
    fconstructor
    field_simp
    FormallySmooth R (Π i, A i) ↔ ∀ i, FormallySmooth R (A i) := by
    Function.Surjective (colimitLimitToLimitColimit F) := by
    gcongr
    gcongr
    gcongr
    gcongr with n hn
    gcongr with n hn
    grw [← hcε]
    HasIntegral.{u, v, v} I l f μ.toBoxAdditive.toSMul (∫ x in I, f x ∂μ) := by
    have (n : Fin N) : (|a| + y n + ε') * μ.real (E n) =
    have :
    have :
    have : Tendsto (f · x) atTop (𝓝 <| g x) :=
    have : Tendsto (fun n => ∫⁻ x in I, ‖f n x - g x‖₊ ∂μ) atTop (𝓝 0) :=
    have : tsupport f ⊆ ⋃ n, (V n).carrier := calc
    have : ∀ i : I, ∃ a : A i →ₐ[R] B ⧸ Ideal.span {1 - e i}, ∀ x,
    have : ∑ i, μ.real (E i) = μ.real K := by
    have := fun i ↦ exists_eq_pow_mul_of_is_compact_of_quasi_separated_space_aux
    have := H _ hi''
    have := hs'.to_subtype
    have A : ∀ n, AEStronglyMeasurable (fun x ↦ g n x • f x) μ :=
    have B : Integrable bound μ := by
    have C : ∀ n, ∀ᵐ x ∂μ, ‖g n x • f x‖ ≤ bound x := by
    have D : ∀ᵐ x ∂μ, Tendsto (fun n => g n x • f x) atTop (𝓝 (s.indicator f x)) := by
    have e : ∀ j,
    have g : ∀ j, k j ⟶ k' := fun j => IsFiltered.toSup (Finset.univ.image k) ∅ (by simp)
    have h : E n ⊆ tsupport f := by rw [hE.1]; exact subset_iUnion _ _
    have h : ∀ n, (y n - ε') * μ.real (E n) ≤ ∫ x in (E n), f x ∂μ := by
    have h : ∑ n : Fin N, y n ≤ N * b := by
    have h n x (hx : x ∈ E n) := lt_add_of_le_of_pos ((hE.2.2.1 n x hx).right) hε'.1
    have h x : 0 ≤ (∑ n, g n) x := by simpa using Fintype.sum_nonneg fun n ↦ (hg.2.2.1 n x).1
    have h' n := Eq.trans_ne
    have h1 : e (y, v) = (y, φ p y v) := heuφ _ ⟨(id hyp : (y, v).fst ∈ u p), trivial⟩
    have h2 : e (y, v) = (y, φ p' y v) := heuφ _ ⟨(id hyp' : (y, v).fst ∈ u p'), trivial⟩
    have h_ε' := (div_pos hε'.1 (Nat.cast_pos'.mpr hN))
    have hdisjoint := pairwiseDisjoint_leftCoset_cover_const_of_index_eq hcovers' h.symm
    have hfgi : ∀ (n), ∀ J ∈ π, IntegrableOn (fun x => ‖f n x - g x‖) J μ := fun n J hJ =>
    have hfi : ∀ (n), ∀ J ∈ π, IntegrableOn (f n) (↑J) μ := fun n J hJ =>
    have hgi : ∀ J ∈ π, IntegrableOn g (↑J) μ := fun J hJ => hgi.mono_set (π.le_of_mem' J hJ)
    have hi'' : S' (i' ≫ i) := ⟨_, _, _, hi, hi', rfl⟩
    have hJ' (x) (hx : x ∈ RingHom.ker (Ideal.Quotient.mk J)) : IsNilpotent x := by
    have hk' (i) (hi : i ∈ s ∧ (H i).FiniteIndex) (hi' : c ≤ g i • (H i : Set G)) :
    have hNxn : ∀ J ∈ π.filter fun J => Nx (π.tag J) = n, Nx (π.tag J) = n := fun J hJ =>
    have hrn : ∀ J ∈ π.filter fun J => Nx (π.tag J) = n,
    have hs₁ (i : s) : i.1.1 ≤ S := by
    have hs₂ (i : s) : i.1.1 ≤ U.1 := by
    have hy' : Ideal.Quotient.mk (Ideal.span {1 - e i}) (y * e i) = a i x := by
    have hι : ∀ i x, ι i x = 0 → (e i) * x = 0 := by
    have k'O : k' ∈ O := Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    have kfO : ∀ {j j'} (f : j ⟶ j'), kf f ∈ O := fun {j} {j'} f =>
    have s : ∀ {j₁ j₂ j₃ j₄} (f : j₁ ⟶ j₂) (f' : j₃ ⟶ j₄), gf f ≫ i f = hf f' ≫ i f' := by
    have w :
    have wf :
    have z := fun j => jointly_surjective' (limit.π (curry.obj F ⋙ Limits.colim) j x)
    have ⟨j, hj, hjfi⟩ := exists_finiteIndex_of_leftCoset_cover hcovers
    have ⟨k₁, hik₁, hk₁, hxk₁⟩ := hk' i hi hi'
    have ⟨k₂, hjk₂, hk₂, hxk₂⟩ := hk' j hj hj'
    have ⟨x, hx⟩ : (t j hj hjfi).Nonempty := Finset.nonempty_coe_sort.mp
    if hy : y ∈ U then Φ₀ ⟨y, hy⟩ else ContinuousLinearEquiv.refl 𝕜 F
    iInf₂_le i (Finset.mem_filter.mpr ⟨hi, hfi⟩)
    induction n with
    integral of `g`. -/
    integral sum by `f (Nx x)`; then we replace each `μ J • f (Nx (π.tag J)) (π.tag J)`
    intro h i hi j hj hij c hi' hj' x hx
    intro n
    intro s H V i hi
    intro S hS U hU hSU f x
    intro V' i' hi'
    intro V₁ V₂ V₃ g₁ g₂ g₃ g₄ S₁ S₂ e
    intro x
    intro x
    intro x hx
    intro x hx
    intro x m n hmn
    intro x y hyu
    intro y hy
    intro y hy
    let bound : M → ℝ := K.indicator (fun x ↦ ‖f x‖)
    let gf : ∀ {j j'} (f : j ⟶ j'), k' ⟶ kf f := fun f => (w f).choose_spec.choose
    let H : Finset (Σ' (X Y : K) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    let hf : ∀ {j j'} (f : j ⟶ j'), k' ⟶ kf f := fun f =>
    let i : ∀ {j j'} (f : j ⟶ j'), kf f ⟶ k'' := fun {j} {j'} f => i' (kfO f)
    let iso : B ≃ₐ[R] ∀ i, B ⧸ Ideal.span {1 - e i} :=
    let J' := fun i ↦ J.map (Ideal.Quotient.mk (Ideal.span {1 - e i}))
    let k : J → K := fun j => (z j).choose
    let k' : K := IsFiltered.sup (Finset.univ.image k) ∅
    let kf : ∀ {j j'} (_ : j ⟶ j'), K := fun f => (w f).choose
    let O :=
    let y : ∀ j, F.obj (j, k j) := fun j => (z j).choose_spec.choose
    let ι : ∀ i, (B ⧸ J →ₐ[R] (B ⧸ _) ⧸ J' i) := fun i ↦ Ideal.quotientMapₐ _
    linarith
    mem_span_range_iff_exists_fun.mp (h'.le (Ideal.mem_map_of_mem _ hg))
    Nat.rec g fun _ G' ↦ mk fun p ↦ coeff (p + 1) G' - ∑ i, T G' i * coeff (p + 1) (F i)
    obtain ⟨e, he, he'⟩ := ((CompleteOrthogonalIdempotents.single A).map
    obtain ⟨g', hg⟩ := exists_continuous_sum_one_of_isOpen_isCompact (fun n ↦ (V n).2) f.2 this
    obtain ⟨i, -, hi⟩ :=
    obtain ⟨k'', i', s'⟩ := IsFiltered.sup_exists O H
    obtain ⟨n₁, y₁, hy₁⟩ :=
    obtain ⟨n₂, y₂, hy₂⟩ :=
    obtain ⟨r, hr⟩ := (Metric.isCompact_iff_isClosed_bounded.mp
    obtain ⟨s, hs', hs⟩ :=
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (a i x)
    of `fᵢ` over the boxes of this prepartition. For each `x`, we choose `r (Nx x)` as the radius
    PreservesCoproduct.iso (functorToAction F) gZ
    Presieve.IsSheaf J (G.sheafify J).toFunctor := by
    rcases exists_contMDiff_support_eq_eq_one_iff I isOpen_thickening hs.isClosed
    refine
    refine (ContMDiffOn.congr (h2φ ⟨x, hx⟩) ?_).mono inter_subset_right
    refine (ContMDiffOn.congr (hφ ⟨x, hx⟩) ?_).mono inter_subset_right
    refine (heφ x).2 ?_
    refine (hΦ y (hUu x hyu)).trans ?_
    refine (this.eventually (ge_mem_nhds ε0')).exists.imp fun N hN => ?_
    refine (X.sheaf.objSupIsoProdEqLocus_inv_eq_iff _ _ _ (X.basicOpen_res _
    refine @Subsingleton.elim _
    refine dist_sum_sum_le_of_le _ fun J _ => ?_; dsimp
    refine dist_sum_sum_le_of_le _ fun J hJ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine fun n ↦ h _ (g_diff n) ?_
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD.index_ne_zero))
    refine le_trans ?_ hN₀
    refine lt_top_iff_ne_top.mp ?_
    refine norm_integral_le_of_norm_le (hfgi _ J hJ) (Eventually.of_forall fun x => ?_)
    refine Set.iUnion_congr fun hi => ?_
    refine Set.iUnion_congr fun i => ?_
    refine Sigma.hom_ext _ _ (fun j ↦ ?_)
    refine Subtype.ext ?_
    refine ⟨fun h => ⟨⟨x, h⟩, hux _⟩, ?_⟩
    refine ⟨u ⟨x, hx⟩, hu ⟨x, hx⟩, hux _, ?_⟩
    refine ⟨u ⟨x, hx⟩, hu ⟨x, hx⟩, hux _, ?_⟩
    replace he' : ∀ i, Ideal.Quotient.mk J (e i) = g (Pi.single i 1) := congr_fun he'
    replace hs : S ⊓ U.1 = iSup fun i : s => (i : X.Opens) := by ext1; simpa using hs
    rintro ⟨x, hx⟩
    rw [(heφ x).1]
    rw [dist_eq_norm, ← integral_sub (hfi _ J hJ) (hgi J hJ)]
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    rw [eq_bot_iff]
    rw [eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr hD.index_ne_zero), Finset.sum_mul,
    rw [Finset.mem_filter, Set.iUnion_and]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, this, ← Finset.sum_mul]
    rw [hUu']
    rw [hΦφ ⟨x, hx⟩ y hy]
    rw [hΦφ ⟨x, hx⟩ y hy]
    rw [mem_iUnion]
    rw [one_mul, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD.index_ne_zero), mul_one,
    rw [op_comp, F.map_comp] at this
    rw [rieszMeasure, ← coe_toContinuousMap, ← ContinuousMap.toFun_eq_coe,
    rw [Set.mem_ofPred_eq] at hi hj
    rw [← comp_apply, ← Functor.map_comp, ← comp_apply, Functor.map_comp]
    rw [← dist_eq_norm']; exact hNxε _
    rw [← dist_eq_norm, ← dist_eq_norm, dist_nndist, dist_nndist, NNReal.coe_le_coe, ←
    rw [← hcovers, ← Finset.univ.filter_union_filter_not_eq (fun k => (H k.1).FiniteIndex),
    rw [← hk, Set.iUnion₂_congr fun i hi => by rw [← (Finset.mem_filter.mp hi).2]]
    rw [← hπp.iUnion_eq, Prepartition.iUnion_def',
    rw [← hπp.iUnion_eq, π.measure_iUnion_toReal, sum_mul, integralSum]
    rw [← integral_indicator hs.measurableSet]
    rw [← Iso.inv_comp_eq]
    rw [← map_sum Λ g _]
    rw [← s.filter_union_filter_not_eq (fun i => (H i).FiniteIndex)] at hcovers
    rw [← Set.singleton_subset_iff] at hxk₁ hxk₂ ⊢
    rw [← π.sum_fiberwise fun J => Nx (π.tag J), ← π.sum_fiberwise fun J => Nx (π.tag J)]
    simp [hab.2]
    simp only [AlgHom.comp_toLinearMap, AlgEquiv.toAlgHom_toLinearMap,
    simp only [coe_sum, smul_eq_mul, coe_mul, Pi.mul_apply,
    simp only [Finset.sum_add_distrib, Finset.sum_add_distrib,
    simp only [h, Iso.inv_hom_id_assoc]
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
    simp_rw [colimit_eq_iff] at w
    simp_rw [mul_add, this]
    simpa [g_supp] using vK n
    simpa [hT _ H] using sub_const_eq_X_mul_shift (G n - ∑ i, C (T (G n) i) * F i)
    simpa [show (N : ℝ) ≠ 0 by simp [hN.ne.symm], mul_comm _ ε', div_eq_mul_inv, mul_assoc]
    simpa using!
    SimpleFunc.approxOn g hg.measurable (range g ∪ {0}) 0 (by simp)
    SimpleFunc.integrable_approxOn_range hg.measurable hgi
    suffices (functorToAction F).map (gf j) = (gu j).inv ≫ i' j by
    the integral sum of `f` over any tagged prepartition is `δᵢ`-close to the sum of integrals
    to `r`, the integral sum is `(μ I + 1 + 1) * ε`-close to the Bochner integral. -/
    trans Ideal.Quotient.mk J (y * e i)
    use (X.sheaf.objSupIsoProdEqLocus S U.1).inv ⟨⟨_ * _, _ * _⟩, this⟩
    use 0, f
    use Finset.univ.sup n + n₁ + n₂
    use iso.symm.toAlgHom.comp (AlgHom.pi fun i ↦ (a i).comp (Pi.evalAlgHom R A i))
    | succ n IH =>
    | zero => simp [G]
    · -- This unfolds `X.sheaf`
    · -- This unfolds `X.sheaf`
    · -- We can do this componentwise:
    · -- We construct the pre-image (which, recall is meant to be a point
    · by_cases hfi : (H i).FiniteIndex <;>
    · by_cases hfi : (H i).FiniteIndex <;>
    · calc
    · calc
    · congr 1; apply iso.injective; ext j
    · exact Λ.map_nonneg (fun x ↦ h x)
    · have : ι i (Ideal.Quotient.mk J (y * e i)) = ι i (g (Pi.single i x)) := by
    · have h' x (hx : x ∈ K) : (∑ n, g n) x = 1 := by simp [hg.2.1 hx]
    · refine sum_congr rfl fun J hJ => ?_
    · refine sum_congr rfl fun J hJ => ?_
    · rw [of_not_not (FiniteIndex.mk.mt hfi), Nat.cast_zero, inv_zero, zero_mul]
    · rw [smul_eq_mul, mul_comm]
    · rw [← relIndex_mul_index (hD_le i.2 hfi), Nat.cast_mul, mul_comm,
    · simp [hg.2.1 hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
    ∀ᵐ x ∂μ, f x = 0 := by
    ∃ (n : ℕ) (y : Γ(X, U)), y |_ X.basicOpen f = (f |_ X.basicOpen f) ^ n * x := by
    ∃ (Φ : B → F ≃L[𝕜] F) (U : Set B) (hU₀ : IsOpen U) (hΦ :
    ∧ Tendsto u atTop (𝓝 0) := exists_seq_strictAnti_tendsto' δpos
    ⟨_, hδ, fun n ↦ thickening_subset_cthickening_of_le (u_pos n).2.le _⟩
    ⟨div_pos (sub_pos.mpr hab.1) (Nat.cast_pos'.mpr hN), hε'⟩
    ⟨⟨⟨j, hj⟩, ⟨x, dite_eq_left hjfi ▸ hx⟩⟩, hjfi, ite_eq_left hjfi⟩
  -- `D`, as the finite intersection of subgroups of finite index, also has finite index.
  -- `uₙ`-neighborhood of `s`, where `uₙ` tends to zero. Then each integral `∫ gₙ f` vanishes,
  -- and by dominated convergence these integrals converge to `∫ x in s, f`.
  -- Choose `N` positive and sufficiently large such that `ε'` is sufficiently small
  -- Choose `N` such that the integral of `‖f N x - g x‖` is less than or equal to `ε`.
  -- choose a sequence of smooth functions `gₙ` equal to `1` on `s` and vanishing outside of the
  -- Choose an interval `(a, b)` which contains the range of `f`.
  -- deduce that `∫ x in s, f = 0` as each integral `∫ gₙ f` vanishes by assumption
  -- Define a partition of unity subordinated to the sets `V`
  -- Define sets `V` which are open approximations to the sets `E`
  -- Each subgroup of finite index in the covering is the union of finitely many cosets of `D`.
  -- First we replace an `ae_strongly_measurable` function by a measurable one.
  -- For each `x`, we choose `Nx x ≥ N₀` such that `dist (f Nx x) (g x) ≤ ε`.
  -- from the cosets of `D` into which they have been decomposed.
  -- Introduce notation for the partition of the range.
  -- it suffices to show that the integral of the function vanishes on any compact set `s`
  -- main fact: the integral of `∫ gₙ f` tends to `∫ x in s, f`.
  -- record topological properties of `M`
  -- Since `D` is the unique subgroup of finite index whose cosets occur in the new covering,
  -- Suffices to show that `Λ f ≤ ∫ x, f x ∂μ + ε` for arbitrary `ε`.
  -- Take a partition of the support of `f` into sets `E` by partitioning the range.
  -- the cosets of the other subgroups can be omitted.
  -- The measure of each `E n` is finite.
  -- The proof is completed by a chain of inequalities.
  -- The result follows by restoring the original cosets of subgroups of finite index
  -- There is at least one coset of a subgroup of finite index in the original covering.
  -- Therefore a coset of `D` occurs in the new covering.
  -- We also choose a convergent series with `∑' i : ℕ, δ i < ε`.
  -- We construct a cover of `G` by the cosets of subgroups of infinite index and of `D`.
  /- Now consider `ε > 0`. We need to find `r` such that for any tagged partition subordinate
  /- Now consider the sequence of simple functions
  /- Now we prove the estimate in 3 "jumps": first we replace `g x` in the formula for the
  /- Since each simple function `fᵢ` is integrable, there exists `rᵢ : ℝⁿ → (0, ∞)` such that
  [BorelSpace X]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [TopologicalSpace HB] [ChartedSpace HB B] {IB : ModelWithCorners 𝕜 EB HB}
  apart choose g g_supp g_diff g_range hg using this
  apart choose gZ gf gu _ _ h using fun i ↦ exists_lift_of_mono_of_isConnected F X (f i) (i' i)
  apart choose Nx hNx hNxε using this
  apart choose t ht using fun i hi hfi =>
  apart choose W i₁ i₂ hi₂ h₁ h₂ using this
  apart choose! T hT using fun g (hg : g ∈ I) ↦
  apart choose! φ u hu hUu hux hφ h2φ heφ using h
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hf (fun s hs ↦ Eq.symm ?_)
  apply hux
  apply le_iff_forall_pos_le_add.mpr
  borelize E
  calc Λ f
  cases nonempty_fintype I
  CategoryTheory.Limits.Types.FilteredColimit CategoryTheory.Functor
  classical
  classical
  classical
  classical
  clear! f
  congrm (_, ?_)
  constructor
  dsimp
  dsimp [-Sieve.bind_apply] at *
  dsimp at hT
  dsimp only [TopCat.Presheaf.restrictOpenCommRingCat_apply]
  evalTactic t
  exact h₁ _ _ hi
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (subset_span (Set.mem_range_self _))
  exact mono_of_mono_map (functorToAction F) (heq ▸ mono_comp _ _)
  g.assign (mkApp2 (.const ``id [0]) ty h)
  g.assign (mkApp2 (.const ``id [0]) ty h)
  have : SeparableSpace (range g ∪ {0} : Set E) := hg.separableSpace_range_union_singleton
  have : x''.Compatible := by
  have : ∀ n, ∃ (g : M → ℝ), support g = v n ∧ CMDiff ∞ g ∧ Set.range g ⊆ Set.Icc 0 1
  have : ∀ n, ∫ x, g n x • f x ∂μ = 0 := by
  have : ∀ x, ∃ N₁, N₀ ≤ N₁ ∧ dist (f N₁ x) (g x) ≤ ε := fun x ↦ by
  have := ChartedSpace.locallyCompactSpace H M
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := fun (V) (i : V ⟶ U) (hi : S' i) => hi
  have := I.locallyCompactSpace
  have := I.secondCountableTopology
  have H : ∀ s, x''.IsAmalgamation s.1 → x.IsAmalgamation s := by
  have h2Φ : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun y => ((Φ y).symm : F →L[𝕜] F)) U := by
  have hcovers' : ⋃ k ∈ Finset.univ, f k • (K k : Set G) = Set.univ := by
  have hD : D.FiniteIndex := finiteIndex_iInf' _ <| by simp
  have hD_le {i} (hi : i ∈ s) (hfi : (H i).FiniteIndex) : D ≤ H i :=
  have hdensity : ∑ i ∈ s, ((H i).index : ℚ)⁻¹ =
  have hE' (n : Fin N) : μ (E n) ≠ ∞ := by
  have heq : (functorToAction F).map (Sigma.desc gf) = (t.symm ≪≫ u' ≪≫ is2.symm).inv ≫ i := by
  have heuφ : ∀ x : U, EqOn e (fun q => (q.1, φ x q.1 q.2)) (u x ×ˢ univ) := fun x p hp ↦ by
  have hfg_mono : ∀ (x) {m n}, m ≤ n → ‖f n x - g x‖ ≤ ‖f m x - g x‖ := by
  have hfi : ∀ n, IntegrableOn (f n) I μ :=
  have hfi' := fun n => ((f n).hasBoxIntegral μ I l hl).integrable
  have hG : ∀ n, G n ∈ I := Nat.rec hg fun n IH ↦
  have hG' (n : ℕ) (H : G n ∈ I) : G n - ∑ i, C (T (G n) i) * F i = X * G (n + 1) := by
  have hHD (i) : ¬(H i).FiniteIndex → H i ≠ D := fun hfi hD' => (hD' ▸ hfi) hD
  have hU' : IsOpen U := by
  have hUu' : U = ⋃ i, u i := by
  have huφ : ∀ (x x' : U) (y : B), y ∈ u x → y ∈ u x' → φ x y = φ x' y := fun p p' y hyp hyp' ↦ by
  have hΦ : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun y => (Φ y : F →L[𝕜] F)) U := by
  have hΦ : ∀ (y) (hy : y ∈ U), Φ y = Φ₀ ⟨y, hy⟩ := fun y hy => dite_eq_left hy
  have hΦφ : ∀ x : U, ∀ y ∈ u x, Φ y = φ x y := by
  have h₁ (n : ℕ) : g - ∑ i, trunc n (H i) * F i = X ^ n * G n := by
  have h₂ : g = ∑ i, H i * F i := by
  have L : Tendsto (fun n ↦ ∫ x, g n x • f x ∂μ) atTop (𝓝 (∫ x in s, f x ∂μ)) := by
  have ⟨k, hkfi, hk⟩ : ∃ k, (H k.1.1).FiniteIndex ∧ K k = D :=
  intro g hg
  intro V i hi
  intro ε hε
  let (xs, g) ← (← getMainGoal).revert (← getFVarIds xs)
  let (xs, g) ← g.revert ((← g.getDecl).lctx.getFVarIds.filter (!old.contains ·))
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let D := ⨅ k ∈ s.filter (fun i => (H i).FiniteIndex), H k
  let f (k : κ) : G := g k.1 * k.2.val
  let G : ℕ → R⟦X⟧ :=
  let g ← getMainGoal
  let H (i : Fin n) : R⟦X⟧ := mk fun n ↦ T (G n) i
  let h ← g.withContext (mkFreshExprSyntheticOpaqueMVar ty)
  let h ← g.withContext (mkFreshExprSyntheticOpaqueMVar ty)
  let i' (j : ι) : f j ⟶ (functorToAction F).obj X := Sigma.ι f j ≫ t.hom ≫ i
  let is2 : (functorToAction F).obj (∐ gZ) ≅ ∐ fun i => (functorToAction F).obj (gZ i) :=
  let K (k : κ) : Subgroup G := if (H k.1).FiniteIndex then D else H k.1
  let K := tsupport f
  let old := (← (← getMainGoal).getDecl).lctx
  let S' := Sieve.bind S fun Y f hf => G.sieveOfSection (x f hf).1
  let ty ← g.getType
  let ty ← g.getType
  let u' : ∐ f ≅ ∐ fun i => (functorToAction F).obj (gZ i) := Sigma.mapIso gu
  let v : ℕ → Set M := fun n ↦ thickening (u n) s
  let x'' : Presieve.FamilyOfElements F S' := fun V i hi => F.map (i₁ V i hi).op (x _ (hi₂ V i hi))
  let y : Fin N → ℝ := fun n ↦ a + ε' * (n + 1)
  let ε' := (b - a) / N
  let κ := (i : s) × { x // x ∈ if h : (H i.1).FiniteIndex then t i.1 i.2 h else {1} }
  let μ := rieszMeasure Λ
  let Φ : B → F ≃L[𝕜] F := fun y =>
  let Φ₀ : U → F ≃L[𝕜] F := iUnionLift u (fun x => φ x ∘ (↑)) huφ U hUu'.le
  lift ε to ℝ≥0 using ε0.le; rw [NNReal.coe_pos] at ε0; have ε0' := ENNReal.coe_pos.2 ε0
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, a < b ∧ range f ⊆ Ioo a b := by
  obtain ⟨E, hE⟩ := range_cut_partition f a hε'.1 N <| by
  obtain ⟨g, hg⟩ : ∃ g : Fin N → C_c(X, ℝ), (∀ n, tsupport (g n) ⊆ (V n).carrier) ∧
  obtain ⟨K, K_compact, vK⟩ : ∃ K, IsCompact K ∧ ∀ n, v n ⊆ K :=
  obtain ⟨n, F, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  obtain ⟨N, hN, hε'⟩ := RealRMK.exists_nat_large (b - a) (2 * μ.real K + |a| + b) hε
  obtain ⟨N₀, hN₀⟩ : ∃ N : ℕ, ∫ x in I, ‖f N x - g x‖ ∂μ ≤ ε := by
  obtain ⟨t, ht, ht'⟩ := hF _ (J.bind_covering hS fun V i hi => (x i hi).2) _ this
  obtain ⟨u, -, u_pos, u_lim⟩ : ∃ u, StrictAnti u ∧ (∀ (n : ℕ), u n ∈ Ioo 0 δ)
  obtain ⟨V, hV⟩ : ∃ V : Fin N → Opens X, ∀ n, E n ⊆ (V n) ∧ (∀ x ∈ V n, f x < y n + ε') ∧
  obtain ⟨δ, δpos, hδ⟩ : ∃ δ, 0 < δ ∧ IsCompact (cthickening δ s) := hs.exists_isCompact_cthickening
  obtain ⟨ι, hf, f, t, hc⟩ := has_decomp_connected_components' Y
  rcases hf.aestronglyMeasurable with ⟨g, hg, hfg⟩
  rcases NNReal.exists_pos_sum_of_countable ε0.ne' ℕ with ⟨δ, δ0, c, hδc, hcε⟩
  refine (dist_triangle4 _ (∑ J ∈ π.boxes, μ.real J • f (Nx <| π.tag J) (π.tag J))
  refine (isSeparated _ hF.isSeparated).isSheaf fun U S hS x hx ↦ ?_
  refine add_le_add_three ?_ ?_ ?_
  refine BoxIntegral.HasIntegral.congr_ae ?_ hfg.symm hl
  refine compact_open_induction_on U hU ?_ ?_
  refine HasIntegral.of_mul (μ.real I + 1 + 1) fun ε ε0 => ?_
  refine hJI.antisymm' ?_
  refine J.superset_covering ?_ (J.bind_covering hS fun V i hi => (x i hi).2)
  refine ⟨?_, ?_, ?_⟩
  refine ⟨r, fun c => l.rCond_of_bRiemann_eq_false hl, fun c π hπ hπp => ?_⟩
  refine ⟨Φ, U, hU', hΦ, h2Φ, hU, fun p hp => ?_⟩
  refine ⟨∐ gZ, Sigma.desc gf, t.symm ≪≫ u' ≪≫ is2.symm, ?_, by simp [heq]⟩
  refine ⟨⟨t, _⟩, H ⟨t, ?_⟩ ht⟩
  replace h' := h'.antisymm (Ideal.map_mono hJI)
  replace hcovers' : ⋃ i ∈ Finset.univ.filter (K · = D), f i • (D : Set G) = Set.univ := by
  replace hG' := fun n ↦ hG' n (hG n)
  replace hε' : 0 < ε' ∧ ε' * (2 * μ.real K + |a| + b + ε') ≤ ε :=
  replaceMainGoal [(← h.mvarId!.introNP xs.size).2]
  replaceMainGoal [(← h.mvarId!.introNP xs.size).2]
  revert hU' f x
  rw [add_mul, add_mul, one_mul]
  rw [heuφ ⟨p.fst, hp.1⟩ ⟨hux _, hp.2⟩]
  rw [ht _ hi]
  rw [hU] at hp
  rw [hΦφ]
  rw [h₂]
  rw [integral_congr_ae hfg]; have hgi : IntegrableOn g I μ := (integrable_congr hfg).1 hf
  rw [SetCoe.forall'] at h
  rw [submodule_span_eq, map_span, ← Set.range_comp] at h'
  set f : ℕ → SimpleFunc (ι → ℝ) E :=
  set r : ℝ≥0 → (ι → ℝ) → Ioi (0 : ℝ) := fun c x => (hfi' <| Nx x).convergenceR (δ <| Nx x) c x
  simpa [this] using L
  TopologicalSpace MeasureTheory
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f f' : M → F} {μ : Measure M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  · -- Equality since `∑ i : Fin N, (g i)` is equal to unity on the support of `f`
  · -- Given `f : 𝒪(S ∪ U), x : 𝒪(X_f)`, we need to show that `f ^ n * x` is the restriction of
  · -- Rearrange the sums
  · -- Rough bound of the sum
  · -- Use that `f ≤ y n + ε'` on `V n`
  · -- Use that `y n - ε' ≤ f x` on `E n`
  · -- Use that `Λ (g n) ≤ μ (V n)).toReal ≤ μ (E n)).toReal + ε' / N`
  · -- Use that `μ K ≤ Λ (∑ n, g n)`
  · /-  For the last jump, we use the fact that the distance between `f (Nx x) x` and `g x` is less
  · /- Since each `f (Nx <| π.tag J)` is `ε`-close to `g (π.tag J)`, replacing the latter with
  · /- We group the terms of both sums by the values of `Nx (π.tag J)`.
  · exact fun _ ↦ of_pi A
  · intro _ f x
  · refine fun H ↦ .of_comp_surjective fun B _ _ J hJ g ↦ ?_
  · rw [hdensity, mul_inv_eq_one₀ (Nat.cast_ne_zero.mpr hD.index_ne_zero),
  · rw [hdensity]
  · rw [← hcovers', Set.iUnion_sigma, Set.iUnion_subtype]
-- Authors: Andrew Yang
-- Authors: Andrew Yang
-- Authors: Antoine Chambert-Loir, Richard Copley
-- Authors: Christian Merten
-- Authors: Floris van Doorn, Heather Macbeth
-- Authors: Kim Morrison
-- Authors: Riccardo Brasca, Anthony Fernandes, Marc Robin
-- Authors: Sébastien Gouëzel
-- Authors: Yoh Tanimoto, Oliver Butterley
-- Authors: Yury Kudryashov
-- Copyright (c) 2020 Kim Morrison. All rights reserved.
-- Copyright (c) 2021 Yury Kudryashov. All rights reserved.
-- Copyright (c) 2022 Andrew Yang. All rights reserved.
-- Copyright (c) 2022 Floris van Doorn, Heather Macbeth. All rights reserved.
-- Copyright (c) 2023 Sébastien Gouëzel. All rights reserved.
-- Copyright (c) 2024 Andrew Yang. All rights reserved.
-- Copyright (c) 2024 Antoine Chambert-Loir, Richard Copley. All rights reserved.
-- Copyright (c) 2024 Christian Merten. All rights reserved.
-- Copyright (c) 2024 Yoh Tanimoto. All rights reserved.
-- Copyright (c) 2025 Riccardo Brasca. All rights reserved.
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
/-! Mathlib's proofs, copied from the imported files and changed: what `choose` gives is kept as variables. -/
elab "apart " t:tactic : tactic => do
elab "apart_from " xs:(colGt ident)* : tactic => withMainContext do
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end Algebra.FormallySmooth
end AlgebraicGeometry
end CategoryTheory
end CategoryTheory
end CategoryTheory.Limits
end Construction
end Manifold
end MeasureTheory
end PowerSeries
end PreGaloisCategory
end RealRMK
end Subgroup
end X_notMem
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.CategoryTheory.Galois.Full
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.Geometry.Manifold.VectorBundle.FiberwiseLinear
import Mathlib.GroupTheory.CosetCover
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Smooth.Pi
include hcovers
namespace Algebra.FormallySmooth
namespace AlgebraicGeometry
namespace CategoryTheory
namespace CategoryTheory
namespace CategoryTheory.Limits
namespace MeasureTheory
namespace PowerSeries
namespace PreGaloisCategory
namespace RealRMK
namespace Subgroup
noncomputable section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits.Types
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Prod
open CategoryTheory.Prod
open CompactlySupportedContinuousMap Filter Function Set
open ContMDiffFiberwiseLinear in
open Ideal Set Finset
open IntegrableOn in
open Lean Meta Elab Tactic in
open Lean Meta Elab Tactic in
open Limits CategoryTheory.Functor
open MeasureTheory Filter Metric Function Set TopologicalSpace
open MeasureTheory Metric Set Finset Filter BoxIntegral
open Opposite CategoryTheory
open private RealRMK.exists_nat_large from Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real in
open scoped AlgebraicGeometry
open scoped ENNReal BoundedContinuousFunction CompactlySupported Topology
open scoped Manifold Topology ContDiff
open scoped NNReal ENNReal Topology
open scoped Pointwise
open scoped Topology Manifold ContDiff
open Set TopologicalSpace
open Subfunctor in
open TopologicalSpace
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section
section Construction
section Manifold
section X_notMem
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.TrOv.ae_eq_zero_of_integral_contMDiff_smul_eq_zero [SigmaCompactSpace M]
theorem _root_.TrOv.Algebra.FormallySmooth.pi_iff [Finite I] :
theorem _root_.TrOv.AlgebraicGeometry.exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated (X : Scheme.{u}) (U : X.Opens)
theorem _root_.TrOv.CategoryTheory.Limits.colimitLimitToLimitColimit_surjective :
theorem _root_.TrOv.CategoryTheory.PreGaloisCategory.exists_lift_of_mono (X : C) (Y : Action FintypeCat.{u} (Aut F))
theorem _root_.TrOv.CategoryTheory.Subfunctor.sheafify_isSheaf (hF : Presieve.IsSheaf J F) :
theorem _root_.TrOv.ContMDiffFiberwiseLinear.locality_aux₂
theorem _root_.TrOv.MeasureTheory.IntegrableOn.hasBoxIntegral [CompleteSpace E] {f : (ι → ℝ) → E} {μ : Measure (ι → ℝ)}
theorem _root_.TrOv.PowerSeries.eq_of_le_of_X_notMem_of_fg_of_isPrime {J : Ideal R⟦X⟧} (hJI : J ≤ I) (hXI : X ∉ I)
theorem _root_.TrOv.RealRMK.integral_riesz_aux (f : C_c(X, ℝ)) : Λ f ≤ ∫ x, f x ∂(rieszMeasure Λ) := by
theorem _root_.TrOv.Subgroup.leftCoset_cover_filter_FiniteIndex_aux
universe u
universe u
universe u v
universe w v u
universe w v₁ v₂ v u₁ u₂ u
variable (F : J × K ⥤ Type v)
variable (F : J × K ⥤ Type v)
variable (hXI : X ∉ I) [I.IsPrime]
variable (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
variable [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
variable [CommRing R] {I : Ideal R⟦X⟧} {S : Set R}
variable [FinCategory J]
variable [IsFiltered K]
variable [IsFiltered K]
variable [LocallyCompactSpace X]
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {C : Type*} [Category* C] (F : C ⥤ FintypeCat.{u}) [GaloisCategory C] [FiberFunctor F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*}
variable {F F' : Cᵒᵖ ⥤ Type w} (G G' : Subfunctor F)
variable {G : Type*} [Group G]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {J : Type u₁} {K : Type u₂} [Category.{v₁} J] [Category.{v₂} K] [Small.{v} K]
variable {J : Type u₁} {K : Type u₂} [SmallCategory J] [Category.{v₂} K] [Small.{v} K]
variable {J}
variable {R : Type*}
variable {R : Type*} {I : Type*} (A : I → Type*)
variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)
variable {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {H : ι → Subgroup G} {g : ι → G} {s : Finset ι}
variable {𝕜 B F : Type*} [TopologicalSpace B]
