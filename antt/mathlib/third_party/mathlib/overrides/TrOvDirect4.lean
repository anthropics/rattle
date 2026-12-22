






            (D.map fki ⁻¹ᵁ 𝒱 j₁).2 (D.map fki ⁻¹ᵁ 𝒱 j₂).2))
          (((h𝒱𝒰 _).1.preimage _).isCompact.inter_of_isOpen ((h𝒱𝒰 _).1.preimage _).isCompact
          (by simp [hak]) (by simp [hak]) (by simp; simp [Hom.resLE, hak'])
          (isLimitOpensCone D c hc k (𝒱' j₁ ⊓ 𝒱' j₂)) (i := .mk (𝟙 k))
          (opensDiagramι .. ≫ (Over.forget k).whiskerLeft t) f _
          (Scheme.homOfLE _ (by simp [𝒱']) ≫ ak j₁) (Scheme.homOfLE _ (by simp [𝒱']) ≫ ak j₂)
          (∏ k, w k (g.1 k)) • f i ((g : ∀ i, κ i) i) := by
          c.w, c.w, preimage_basicOpen_top])
          Functor.const_obj_map, Category.comp_id, le_refl]
        $(hj x y)) using 1
        ((D.obj _).presheaf.map (homOfLE le_top).op ((D.map (flk ≫ fkj)).appTop r)) using 1
        ((hU y).preimage (D.map fjy)).isCompact ((U x).2.preimage (D.map fjx).continuous)
        ((U y).2.preimage (D.map fjy).continuous))
        (by aesop) (by simp) (by simp) (by simp) (by simp)
        (D.map (fjx ↑x ↑y) ⁻¹ᵁ U ↑x ⊓ D.map (fjy ↑x ↑y) ⁻¹ᵁ U ↑y) := by
        (D.map (fk'k ≫ fk (hjS x.2 y.2)) ≫ D.map (fjy x y)) ⁻¹ᵁ U y
        (D.map (fl'l (j₁, j₂)) ≫ D.map (flk j₁ j₂) ≫ D.map fki) ⁻¹ᵁ (𝒱 j₁ ⊓ 𝒱 j₂) := by
        (D.map fjy).app (U y) (t y) |_ (D.map fjx ⁻¹ᵁ U x ⊓ D.map fjy ⁻¹ᵁ U y)) (by
        (Set.mem_univ ((c.π.app i).base x)) isOpen_univ
        -Scheme.Hom.comp_appLE, ← Functor.map_comp, hk₁]
        -Scheme.Hom.comp_appLE, ← Functor.map_comp, hk₂]
        ak j₁ = Scheme.homOfLE _ inf_le_right ≫ D.map flk ∣_ _ ≫ ak j₂ := by
        change _ = (c.pt.presheaf.map (homOfLE _).op ≫ c.pt.presheaf.map (homOfLE _).op) s
        Cone.w]
        congr
        congr(($ha).app k.left)])
        D.map fkj ⁻¹ᵁ ((D.map fjx ⁻¹ᵁ U x ⊓ D.map fjy ⁻¹ᵁ U y)) := by simp; rfl
        elementwise_of% Scheme.Hom.comp_appTop, ← Scheme.preimage_basicOpen_top, Functor.map_comp,
        Finset.prod_eq_one, mul_one] <;> simp +contextual [hw₁]
        hk₁ x.2 y.2, hk₂ x.2 y.2, le_inf_iff]
        isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ (𝒱' j₁ ⊓ 𝒱' j₂).isOpen
        refine (Hom.preimage_mono _ (hi' _)).trans ?_
        rfl
        rw [← Functor.map_comp]
        rwa [← preimage_basicOpen_top, ← Hom.comp_preimage, ← Hom.comp_preimage,
        Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType _
        Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE,
        Scheme.Hom.comp_preimage]
        Scheme.Hom.resLE_comp_resLE_assoc] using! congr(Scheme.homOfLE _ e ≫ $(hk j) ≫ Opens.ι _)
        Sieve.ofArrows_mk (I := σ) _ _ ⟨ix, hix⟩, h⟩)
        simp [Scheme.Hom.app_eq_appLE, Scheme.Hom.resLE_appLE]
        simp [← Scheme.Hom.comp_preimage]
        simp only [Functor.const_obj_obj, ← Hom.comp_preimage, t.naturality,
        simp only [← Hom.comp_preimage, Cone.w, 𝒱']; rfl
        simpa [t𝒱] using! congr($(hk' j) ≫ Opens.ι _)
        simpa using hk'.ge (Set.mem_univ x)
        TopCat.Presheaf.restrict, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      (((hU x).preimage (D.map fjx)).isCompact.inter_of_isOpen
      ((D.map fjx).app (U x) (t x) |_ (D.map fjx ⁻¹ᵁ U x ⊓ D.map fjy ⁻¹ᵁ U y) -
      (a.resLE _ _ ((h𝒱'𝒰 _).trans_le j.1.prop.2)) (by
      (D.map fjx).app (U x) (t x) |_ (D.map fjx ⁻¹ᵁ U x ⊓ D.map fjy ⁻¹ᵁ U y) =
      (D.map fjy).app (U y) (t y) |_ (D.map fjx ⁻¹ᵁ U x ⊓ D.map fjy ⁻¹ᵁ U y) := by
      (D.obj i).isBasis_affineOpens.exists_subset_of_mem_open
      (hU : (c.π.app i).base x ∈ U) (t : Γ(D.obj i, U)), (c.π.app i).app U t = s |_ _ := by
      (hU.preimage (D.map (flk ≫ fki))).basicOpen
      (isLimitOpensCone D c hc i U) (s |_ _)
      (IsQuasiAffine.isBasis_basicOpen c.pt).exists_subset_of_mem_open hxU (c.π.app i ⁻¹ᵁ U).isOpen
      (Set.mem_univ (c.π.app i x)) isOpen_univ
      (V := t.app i ⁻¹ᵁ j.1.1.2.1.2.1) (by
      = ∑ g ∈ piFinset fun k ↦ if hk : k = i then hk ▸ {j} else univ, ∏ k, w k (g k) :=
      _ (t𝒱 j) (f.resLE _ _ j.1.1.2.prop.2) _ (isLimitOpensCone D c hc i' (𝒱' j))
      ak ≫ f = Opens.ι _ ≫ t.app k ∧ c.π.app _ ∣_ _ ≫ ak = Opens.ι _ ≫ a := by
      c.π.app k' ⁻¹ᵁ D.map (fk'k ≫ fk (hiS (hσiσ _))) ⁻¹ᵁ U (σi y) := by
      change (c.π.app j ≫ D.map _).base x ∈ (D.obj (i (σi x))).basicOpen (f (σi x))
      change V ≤ (D.map (fk'k ≫ fk (hjS x.2 y.2)) ≫ D.map (fjx ↑x ↑y)) ⁻¹ᵁ U x ⊓
      congr 2
      congr 2
      congr! with j _ g _
      congr(((D.map (fk'k ≫ fk (hjS x.2 y.2))).app _ ≫ (D.obj k').presheaf.map (homOfLE H).op)
      congr(Scheme.homOfLE _ h ≫ $(hak' j))
      convert! congr(c.pt.presheaf.map (homOfLE H).op $hj)
      D.map flk ∣_ _ ≫ ak j₁ = Scheme.homOfLE _ inf_le_right ≫ D.map flk ∣_ _ ≫ ak j₂ := by
      dsimp +instances [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]
      exact (h𝒱𝒰 j).2.symm.trans_le (j.1.prop.2.trans (a.preimage_mono j.1.1.2.prop.2)))
      exact g.2
      exact hσi _)
      exact ⟨fVx.le, fVy.le⟩
      ext k
      Finset.sum_bij' (fun g _ ↦ g) (fun g hg ↦ ⟨g, by simpa using mem_piFinset.1 hg i⟩)
      Functor.const_obj_map, Category.comp_id, le_refl]
      have _ (x) : CompactSpace ↥((opensDiagram D k (𝒱' j₁ ⊓ 𝒱' j₂)).obj x) :=
      IsAffineOpen (Scheme.basicOpen _ f) ∧ c.π.app i x ∈ (Scheme.basicOpen _ f) := by
      isCompact_univ ((D.map fkj).appTop r)) (V := D.map fki ⁻¹ᵁ U) (by
      IsPullback.isoPullback_hom_fst_assoc, hF]
      naturality {k₁ k₂} f₁₂ := by simp [Hom.resLE_comp_resLE] }
      obtain rfl : flk = flk' := by simpa using! h.symm
      obtain ⟨ix, hix, h⟩ : ∃ ix, ∃ (h : ix ∈ σ), (D.map (fk'k ≫ fk (hiS h))).base x ∈ U ix := by
      obtain ⟨⟨l, ⟨⟨⟩⟩, flk⟩, ⟨flk', ⟨⟨⟨⟩⟩⟩, h⟩, e⟩ :=
      refine top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, ?_⟩
      refine ⟨D.map (fk'k ≫ fk (hiS hix)) ⁻¹ᵁ U ix, homOfLE le_top,
      refine ⟨l, flk, by simpa [AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation._simp_1_3] using! e⟩
      rfl)
      rw [Cone.w]
      rw [← cancel_epi (isPullback_opens_inf _ _).isoPullback.hom]
      rw [← Fintype.sum_fiberwise fun g : ∀ k, κ k ↦ g i]
      rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
      rw [← Hom.comp_preimage, c.w fi'i]; exact (h𝒱𝒰 j).2.symm
      rw [← Hom.comp_preimage, ← NatTrans.comp_app, ha]
      rw [← prod_univ_sum, ← prod_mul_prod_compl, Finset.prod_singleton, Finset.sum_eq_single,
      rwa [Cone.w]
      rwa [Scheme.basicOpen_res, eq_comm, inf_eq_right, Functor.map_comp,
      rwa [Scheme.preimage_basicOpen_top, ← elementwise_of% Scheme.Hom.comp_appTop, Cone.w]
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE] using hk
      simp [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      simp [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      simp [this]
      simp [t𝒱, Hom.resLE_comp_resLE, show c.π.app k.left ≫ t.app k.left = a ≫ f from
      simp only [Finset.sum_apply, Pi.smul_apply]
      simp only [map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply,
      simp only [← ConcreteCategory.comp_apply]
      simp only [← ConcreteCategory.comp_apply]
      simp only [← Functor.map_comp, reassoc_of% hl']; rfl
      simp only [← Hom.comp_preimage, c.w_assoc, c.w]; rfl
      simp_rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply, ht, TopCat.Presheaf.restrictOpen,
      simp_rw [sum_smul]
      simpa [AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation._simp_1_3,
      simpa [𝒲] using! hl j₁ j₂)
      · convert! ConcreteCategory.comp_apply _ _ _
      · dsimp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]
      ← ConcreteCategory.comp_apply]
      ← Functor.map_comp, hl'] using! congr((D.map (fl'l (j₁, j₂))).resLE _ _ H ≫ $(hflk j₁ j₂))
      ∀ j, D.map fi'i ⁻¹ᵁ 𝒱 j ≤ t.app i' ⁻¹ᵁ j.1.1.2.1.2.1 := by
      ⟨Scheme.homOfLE _ ?_ ≫ D.map (fi'' _) ∣_ _ ≫ ak j ≫ Opens.ι _, ?_, ?_⟩⟩
    (((X.isBasis_affineOpens).isOpenCover_mem_and_le
    ((S.isBasis_affineOpens).isOpenCover.comap f.base.hom)).comap a.base.hom)
    (.ofArrows (fun x : σ ↦ D.map (fk'k ≫ fk (hiS x.2)) ⁻¹ᵁ U x.1) fun x ↦ homOfLE le_top)
    (a : c.pt ⟶ X) (ha : c.π ≫ t = (Functor.const _).map (a ≫ f)) :
    (c.π.app _ ⁻¹ᵁ U (σi y)) (hσi y) (homOfLE le_top) (homOfLE le_top) ?_⟩
    (Finset.subset_union_left (Finset.mem_image₂.mpr ⟨⟨x, hx⟩, by simp, ⟨y, hy⟩, by simp, rfl⟩))
    (Finset.subset_union_right (Finset.mem_image₂.mpr ⟨⟨x, hx⟩, by simp, ⟨y, hy⟩, by simp, rfl⟩))
    (fun g ↦ prod_nonneg fun _ _ ↦ hw₀ _ _) ?_ (fun _ _ _ ↦ hft _ _) ?_
    (fun x _ ↦ by
    (fun x ↦ (((c.π.app (i x)) ⁻¹ᵁ (D.obj (i x)).basicOpen (f x)).1))
    (fun x ↦ ((c.π.app (i x)) ⁻¹ᵁ (D.obj (i x)).basicOpen (f x)).2.mem_nhds (by exact hi x))
    (fun x ↦ ((c.π.app (i x)) ⁻¹ᵁ U x).2.mem_nhds (by exact hxU x))
    (s : Γ(c.pt, ⊤)) [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] :
    (σ.attach.image₂ (fun (x y : σ) ↦ ⟨j x.1 y.1, i x.1, hjS x.2 y.2, hiS x.2, fjx x y⟩) σ.attach ∪
    (⨆ (x : _) (hx : x ∈ σ), D.map (fk (hiS hx)) ⁻¹ᵁ U x) (by
    (⨆ k, D.map (fj _ (Finset.mem_image_of_mem i (hσiσ k))) ⁻¹ᵁ (D.obj (i _)).basicOpen (f _)) (by
    [IsCofiltered I] [LocallyOfFinitePresentation f]
    [IsQuasiAffine c.pt] :
    [∀ (i : I), CompactSpace (D.obj i)]
    [∀ (i : I), QuasiSeparatedSpace (D.obj i)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    _ = w i j := by
    _ = x i := hf _
    _ = ∑ g : ∀ i, κ i, (∏ i, w i (g i)) • f i (g i) := by
    _ = ∑ j : κ i, (∑ g : {g : ∀ k, κ k // g i = j}, ∏ k, w k (g.1 k)) • f i j := by
    _ = ∑ j : κ i, w i j • f i j := ?_
    _ = ∑ j : κ i, ∑ g : {g : ∀ k, κ k // g i = j},
    apart choose k ak hk hk' using fun j ↦ AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_isAffine
    apart choose k fk hk using fun j ↦ exists_map_preimage_le_map_preimage D c hc (h𝒱𝒰 j).1.isCompact
    apart choose l flk hflk using this
    apply SetLike.coe_injective
    apply_fun (D.obj k).presheaf.map (homOfLE H).op at hk
    congr 2
    congr 2
    convert!
    dsimp [Scheme.Opens.toScheme_presheaf_obj]
    dsimp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict] at hk ⊢
    dsimp [𝒲]
    exact prod_eq_one fun _ _ ↦ hw₁ _
    Finset.subset_union_right (Finset.mem_image₂_of_mem hx hy)
    have (j : Over i) : IsAffine ((opensDiagram D i U).obj j) := hU.preimage (D.map _)
    have (j : s) : IsAffine j.1.1.2.1.1 := j.1.1.2.prop.1
    have (j₁ j₂ : s) : ∃ (l : I) (flk : l ⟶ k), Scheme.homOfLE _ inf_le_left ≫ D.map flk ∣_ _ ≫
    have _ (j k) : IsAffine ((opensDiagram D i' (𝒱' j)).obj k) := ((h𝒱𝒰 _).1.preimage _).preimage _
    have H : (D.map (fkj ≫ fjx) ⁻¹ᵁ U x ⊓ D.map (fkj ≫ fjy) ⁻¹ᵁ U y) ≤
    have H : (D.map fl'k ≫ D.map fki) ⁻¹ᵁ (𝒱 j₁ ⊓ 𝒱 j₂) ≤
    have h : c.π.app l ⁻¹ᵁ D.map flk ⁻¹ᵁ D.map fki ⁻¹ᵁ 𝒱 j ≤ c.π.app k ⁻¹ᵁ D.map fki ⁻¹ᵁ 𝒱 j := by
    have H : V ≤ D.map (fk'k ≫ fk (hjS x.2 y.2)) ⁻¹ᵁ
    have h𝒱'𝒰 (j : s) : c.π.app i' ⁻¹ᵁ 𝒱' j = j.1.1.1 := by
    have i := IsCofiltered.nonempty (C := I).some
    let t𝒱 (j : _) : opensDiagram D i' (𝒱' j) ⟶ (Functor.const (Over i')).obj j.1.1.2.1.2 :=
    let 𝒱' := (D.map fi'i ⁻¹ᵁ 𝒱 ·)
    let 𝒱' := (D.map fki ⁻¹ᵁ 𝒱 ·)
    obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hxr, hrU⟩ :=
    obtain ⟨_, ⟨U, hU : IsAffineOpen U, rfl⟩, hxU, -⟩ :=
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := (D.obj i).isBasis_affineOpens.exists_subset_of_mem_open
    obtain ⟨i'', fi''i', fi'', hi''⟩ := IsCofiltered.wideCospan fun j ↦ (k j).hom
    obtain ⟨i', fi'i, fi', hfi'⟩ := IsCofiltered.wideCospan fk
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
    obtain ⟨j, fjx, fjy, -⟩ := IsCofilteredOrEmpty.cone_objs (i x) (i y)
    obtain ⟨j, r, rfl⟩ := exists_appTop_π_eq_of_isLimit D c hc r
    obtain ⟨j, t, hj⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit _ _
    obtain ⟨k, fki, fkj, -⟩ := IsCofilteredOrEmpty.cone_objs i j
    obtain ⟨k, fkj, hk⟩ := exists_app_map_eq_zero_of_isLimit D c hc
    obtain ⟨l', fl'k, fl'l, hl'⟩ := IsCofiltered.wideCospan (I := s × s) fun x ↦ flk x.1 x.2
    obtain ⟨l, flk, hl⟩ := exists_map_preimage_le_map_preimage D c hc (isCompact_basicOpen _
    refine (Hom.preimage_mono _ (hk _)).trans ?_
    refine this (fun i _ ↦ ?_) rfl
    refine ⟨i'', fi''i' ≫ fi'i, fun j ↦
    refine ⟨i', fi'i, fun j ↦ ?_⟩
    refine ⟨j.left, (D.map j.hom ⁻¹ᵁ U).ι ''ᵁ ⊤, by simpa using hU.preimage (D.map _), ?_, t, ?_⟩
    refine ⟨k, fkj ≫ fjx, fkj ≫ fjy, ?_⟩
    refine ⟨l', fl'k, fun j₁ j₂ ↦ ?_⟩
    refine ⟨l, (D.map (flk ≫ fkj)).appTop r, ?_, ?_⟩
    rw [← cancel_epi (isPullback_morphismRestrict _ _).flip.isoPullback.hom]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    rw [← hfi', Functor.map_comp, Hom.comp_preimage]
    rw [← Scheme.Hom.comp_preimage, Cone.w]
    Scheme.Cover.ι_glueMorphisms ..
    simp [F, Cover.ι_glueMorphisms_assoc, hak]; rfl
    simp [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, -Scheme.Hom.comp_appLE]
    simp [Scheme.Hom.app_eq_appLE]
    simp only [pullback.condition_assoc, IsPullback.isoPullback_hom_snd_assoc,
    simp only [← Hom.comp_preimage, t.naturality, Functor.const_obj_obj,
    simpa [AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation._simp_1_3, Scheme.Hom.resLE_comp_resLE_assoc,
    simpa [AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation._simp_1_3, Scheme.Hom.resLE_comp_resLE_assoc] using!
    simpa [sub_eq_zero, ← ConcreteCategory.comp_apply, -Scheme.Hom.comp_appLE,
    simpa [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base])
    split_ifs with hi
    { app k := (t.app k.left).resLE _ _ <| by
    · change x ∈ c.π.app l ⁻¹ᵁ (D.obj l).basicOpen _
    · convert
    · dsimp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]
    · dsimp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]
    · exact h i hi
    · have : ak j ≫ Opens.ι _ ≫ f = Opens.ι _ ≫ t.app (k j).left := by
    · have e : c.π.app i'' ⁻¹ᵁ D.map (fi''i' ≫ fi'i) ⁻¹ᵁ 𝒱 j ≤ c.π.app i' ⁻¹ᵁ 𝒱' j := by
    · have H : c.π.app j.left ⁻¹ᵁ (D.map j.hom ⁻¹ᵁ U).ι ''ᵁ ⊤ ≤ (c.π.app i ⁻¹ᵁ U).ι ''ᵁ ⊤ := by
    · simp
    · simp only [← Hom.comp_preimage, ← Functor.map_comp, 𝒱', reassoc_of% hi'']; rfl
    · suffices (c.π.app j.1 ≫ D.map j.hom).base x ∈ U by simpa [-Cone.w] using this
    σ.attach.image₂ (fun (x y : σ) ↦ ⟨j x.1 y.1, i y.1, hjS x.2 y.2, hiS y.2, fjy x y⟩) σ.attach)
    ∃ (i : I) (g : D.obj i ⟶ X), c.π.app i ≫ g = a ∧ g ≫ f = t.app i := by
    ∃ (i : I) (t : Γ(D.obj i, ⊤)), s = (c.π.app i).appTop t := by
    ∃ i, IsQuasiAffine (D.obj i) := by
    ∑ g : {g : ∀ k, κ k // g i = j}, ∏ k, w k (g.1 k)
  (t : D ⟶ (Functor.const I).obj S) (f : X ⟶ S) (c : Cone D) (hc : IsLimit c)
  -- `Dⱼ₂ₗ ⁻¹ 𝒱ⱼ₂ ⟶ X` agrees on the intersection in `Dₗ`.
  -- `U ⊆ c`, `V ⊆ X`, `W ⊆ S` such that `U` maps to `V` maps to `W`.
  -- And again by finiteness we may choose a global `l`.
  -- and by finite-ness we may chose a fixed `k` that works for every `j`.
  -- By qcqs, this cover descends to some finite affine open cover `𝒱` of `Dᵢ`.
  -- one can now factor `Dⱼ ⁻¹ 𝒱ⱼ ⟶ lim Dᵢ ⟶ X` through some `Dⱼₖ ⁻¹ 𝒱ⱼ` for each `𝒱ⱼ`,
  -- The open cover of `c := lim Dᵢ` indexed by triplets of affine opens `(U, V, W)` with
  -- Using the affine version `exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_isAffine`,
  -- We may glue the morphisms into `Dₗ ⟶ X` and verify that it indeed satisfies the hypothesis.
  -- We may then find an `l` for each `j₁` and `j₂` such that the map `Dⱼ₁ₗ ⁻¹ 𝒱ⱼ₁ ⟶ X` and
  [Π i, AddCommGroup (E i)] [Π i, Module 𝕜 (E i)] {s : Set ι} {t : Π i, Set (E i)} {x : Π i, E i}
  AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation._simp_1_3 from Mathlib.AlgebraicGeometry.AffineTransitionLimit in
  apart choose i f hf hi using this
  apart choose i U hU hxU t ht using this
  apart choose j fjx fjy hj using this
  apart choose k fki ak hak hak' using this
  apart choose κ _ w f hw₀ hw₁ hft hf using h
  apart choose σi hσiσ hσi using fun x ↦ Set.mem_iUnion₂.mp (hσ.ge (Set.mem_univ x))
  apart choose σi hσiσ hσi using fun x ↦ Set.mem_iUnion₂.mp (hσ.ge (Set.mem_univ x))
  calc
  calc
  cases nonempty_fintype ι
  classical
  classical
  classical
  congr! with j _
  convert congr(c.pt.presheaf.map (homOfLE H).op ((c.π.app k').app _ $(ht₀ ⟨_, hσiσ y⟩))).symm
  dsimp at ht
  evalTactic t
  exact ⟨((hf _).preimage _).preimage _, hy⟩
  ext i
  g.assign (mkApp2 (.const ``id [0]) ty h)
  have (x : c.pt) : ∃ (i : I) (f : Γ(D.obj i, ⊤)),
  have (x : c.pt) : ∃ (i : I) (U : (D.obj i).Opens) (hU : IsAffineOpen U)
  have (x y : c.pt) : ∃ (j : I) (fjx : j ⟶ i x) (fjy : j ⟶ i y),
  have : ∃ k, ∃ (fk : k ⟶ i), ∀ j, ∃ (ak : ↑(D.map fk ⁻¹ᵁ 𝒱 j) ⟶ X),
  have := ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _)).mp (D.obj k').IsSheaf).isSheafFor
  have := Scheme.compactSpace_of_isLimit _ _ hc
  have H : c.π.app (i (σi y)) ⁻¹ᵁ U (σi y) ≤
  have hF (j : s) : (D.map flk ⁻¹ᵁ D.map fki ⁻¹ᵁ 𝒱 j).ι ≫ F = D.map flk ∣_ _ ≫ ak j :=
  have hiS {x} (hx : x ∈ σ) : i x ∈ S := Finset.subset_union_left (Finset.mem_image_of_mem i hx)
  have hjS {x y} (hx : x ∈ σ) (hy : y ∈ σ) : j x y ∈ S :=
  have hk₁ {x y} (hx : x ∈ σ) (hy : y ∈ σ) := hk (hjS hx hy) (hiS hx) (f := fjx x y)
  have hk₂ {x y} (hx : x ∈ σ) (hy : y ∈ σ) := hk (hjS hx hy) (hiS hy) (f := fjy x y)
  have 𝒰 := (c.pt.isBasis_affineOpens).isOpenCover_mem_and_le
  let (xs, g) ← g.revert ((← g.getDecl).lctx.getFVarIds.filter (!old.contains ·))
  let F := 𝒲.glueMorphisms (fun j ↦ D.map flk ∣_ D.map fki ⁻¹ᵁ 𝒱 j ≫ ak j) (fun j₁ j₂ ↦ by
  let g ← getMainGoal
  let h ← g.withContext (mkFreshExprSyntheticOpaqueMVar ty)
  let h𝒲 := (h𝒱.comap (D.map fki).base.hom).comap (D.map flk).base.hom
  let old := (← (← getMainGoal).getDecl).lctx
  let S : Finset _ := σ.image i ∪ Finset.image₂ j σ σ
  let ty ← g.getType
  let 𝒲 := Scheme.openCoverOfIsOpenCover _ (D.map flk ⁻¹ᵁ D.map fki ⁻¹ᵁ 𝒱 ·) h𝒲
  obtain ⟨i', fi'i, hi'⟩ : ∃ (i' : I) (fi'i : i' ⟶ i),
  obtain ⟨i, s, 𝒱, h𝒱, h𝒱𝒰⟩ := Scheme.exists_isOpenCover_and_isAffine D c hc _ 𝒰 fun U ↦ U.2.1
  obtain ⟨j, fj⟩ := IsCofiltered.inf_objs_exists (σ.image i)
  obtain ⟨k', fk'k, hk'⟩ := exists_map_eq_top D c hc
  obtain ⟨k, fk, hk⟩ := IsCofiltered.inf_exists S
  obtain ⟨k, fkj, hk⟩ := exists_map_eq_top D c hc
  obtain ⟨l, flk, hl⟩ : ∃ (l : I) (flk : l ⟶ k), ∀ j₁ j₂, Scheme.homOfLE _ inf_le_left ≫
  obtain ⟨t₀, ht₀, -⟩ := this (fun x ↦ (D.map _).app _ (t x)) fun x y V fVx fVy _ ↦ by
  obtain ⟨y, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp (hk.ge (Set.mem_univ x))
  obtain ⟨σ, hσ⟩ := CompactSpace.elim_nhds_subcover
  obtain ⟨σ, hσ⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ ((c.π.app (i x)) ⁻¹ᵁ U x).1)
  refine mem_convexHull_of_exists_fintype (fun k : Π i, κ i ↦ ∏ i, w i (k i)) (fun g i ↦ f _ (g i))
  refine ⟨k', t₀, TopCat.Presheaf.section_ext c.pt.sheaf _ _ _ fun y hy ↦ c.pt.presheaf.germ_ext
  refine ⟨k, .of_forall_exists_mem_basicOpen _ fun x ↦ ?_⟩
  refine ⟨l, F, ?_, ?_⟩
  replace fj := fun i h ↦ (@fj i h).some
  replaceMainGoal [(← h.mvarId!.introNP xs.size).2]
  rw [← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at this
  rw [← Scheme.preimage_basicOpen_top, ← Scheme.preimage_basicOpen_top]
  simp only [Set.mem_univ, mem_convexHull_iff_exists_fintype, true_implies] at h
  subst hs
  use (D.map fkj).appTop ((D.map (fj _ (Finset.mem_image_of_mem i (hσiσ y)))).appTop (f _))
  wlog hs : s = Set.univ generalizing s t
  · dsimp [Scheme.Opens.toScheme_presheaf_obj]
  · refine (ht (σi y)).symm.trans ?_
  · refine Cover.hom_ext (𝒲.pullback₁ (c.π.app l)) _ _ fun j ↦ ?_
  · refine 𝒲.hom_ext _ _ fun j ↦ ?_
  · rw [← Fintype.prod_sum]
  · rw [← pi_univ_ite]
-- Authors: Andrew Yang, Christian Merten
-- Authors: Yury Kudryashov
-- Copyright (c) 2019 Yury Kudryashov. All rights reserved.
-- Copyright (c) 2025 Andrew Yang. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Mathlib's proofs, copied from the imported files and changed: what `choose` gives is kept as variables. Put in at each use, it swells the terms a hundredfold. -/
elab "apart " t:tactic : tactic => do
end
end
end AlgebraicGeometry
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.Analysis.Convex.Combination
include hc in
include hc in
include hc in
namespace AlgebraicGeometry
open CategoryTheory Limits
open Lean Meta Elab Tactic in
open private AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_isAffine
open Scheme in
open Scheme in
open Set Finset Fintype
open TopologicalSpace in
section
section
set_option backward.defeqAttrib.useBackward true in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
theorem _root_.TrOv.AlgebraicGeometry.exists_appTop_π_eq_of_isLimit [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
theorem _root_.TrOv.AlgebraicGeometry.Scheme.exists_isQuasiAffine_of_isLimit [IsCofiltered I]
theorem _root_.TrOv.AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
theorem _root_.TrOv.mem_convexHull_pi (h : ∀ i ∈ s, x i ∈ convexHull 𝕜 (t i)) : x ∈ convexHull 𝕜 (s.pi t) := by
universe u
variable [IsCofiltered I]
variable {I : Type u} [Category.{u} I] {S X : Scheme.{u}} (D : I ⥤ Scheme.{u})
variable {𝕜 ι : Type*} {E : ι → Type*} [Finite ι] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
