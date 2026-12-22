










































































      + ((u - v) * (w - z) + (w - z) * (u - v)) = 0 := fun u v w z => by ring
      + (s y - Real.sin y) * (s y - Real.sin y)) 0 y := fun y => by
      = (c 0 - Real.cos 0) * (c 0 - Real.cos 0) + (s 0 - Real.sin 0) * (s 0 - Real.sin 0) :=
      le (neg (mul m m)) (add (s x) (neg x)) ∧ le (add (s x) (neg x)) (mul m m)) (x : ℝ) :
      le (neg e) (add (s (plus M n)) (neg y)) ∧ le (add (s (plus M n)) (neg y)) e := by
      near (f y - f x - (y - x) * f' x) (rat ε * size (y - x)) := by
      ∀ x y, x ∈ S → y ∈ S → near (x - y) (rat δ) → near (f x - f y) (rat ε) := by
      ∀ y, y ∈ S → near (x - y) (rat δ) → near (f x - f y) (rat ε) := by
      ∀ y, y ∈ S → near (y - x) (rat δ) → near (f y - f x - (y - x) * d) (rat ε * size (y - x)) := by
      ⟨Real.pi_div_two_pos.le, half_le_self Real.pi_pos.le⟩ (e.trans Real.cos_pi_div_two.symm)
    ((hasDerivAt_shift T.sin_deriv_zero x).const_mul (c x))
    ((hasDerivAt_shift T.sin_deriv_zero x).const_mul (s x)).fun_neg
    (above : ∀ x, x ∈ S → le x m) (least : ∀ c, (∀ x, x ∈ S → le x c) → le m c) : sSup S = m := by
    (add_zero : ∀ x, add x zero = x) (mul_one : ∀ x, mul x one = x) : Ops zero one add mul neg lt le := by
    (below : ∀ e, lt zero e → ∃ q, pos q ∧ lt (rat q) e) (size_eq : ∀ u, |u| = size u)
    (cos_add : ∀ x y, c (add x y) = add (mul (c x) (c y)) (neg (mul (s x) (s y))))
    (e : mul t (Real.cos x) = Real.sin x) : Real.tan x = t := by
    (e : Real.cos p = zero) : Real.pi = add p p := by
    (exists_congr fun δ => and_congr_right fun _ => forall₃_congr fun y _ _ => by rw [G.near_abs, G.size_eq (y - x)])
    (exists_congr fun δ => and_congr_right fun _ => forall₃_congr fun y _ _ => G.near_abs.symm)
    (exp_add : ∀ x y, e (add x y) = mul (e x) (e y)) (lower : ∀ x, le (add one x) (e x)) (x : ℝ) :
    (f := fun t => f t - t * f' x) (f' := fun t => f' t - f' x) (C := rat ε)
    (fun t ht => ((hd t ht.1).mono Set.inter_subset_left).fun_sub (hasDerivAt_mul_const (f' x)).hasDerivWithinAt)
    (fun t ht => G.near_abs.1 (k t x ht.1 hx (G.near_abs.2 (Metric.mem_closedBall.1 ht.2)))) c
    (fun x hx => (hF x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) (hf.intervalIntegrable_of_Icc h)
    (h : le (w n) x) (k : lt x (w (Nat.succ n))) : ⌊x⌋₊ = n := by
    (h : ℝ) (h1 : -(1 / 2) ≤ h) (h2 : h ≤ 1 / 2) : e h ≤ 1 + h + 2 * (h * h) := by
    (h : ∀ x y z, le (m x y) z ↔ le x z ∧ le y z) (x : ℝ) : |x| = m x (neg x) := by
    (h : ∀ x y z, le (m x y) z ↔ le x z ∧ le y z) (x s : ℝ) (h0 : le zero s) (e : mul s s = m x zero) :
    (h : ∀ x y z, le (m x y) z ↔ le x z ∧ le y z) (x y : ℝ) : max x y = m x y := by
    (h : ∀ x y z, le z (m x y) ↔ le z x ∧ le z y) (x y : ℝ) : min x y = m x y := by
    (h0 : le (neg p) a) (h1 : le a p) (e : Real.sin a = s) : Real.arcsin s = a := by
    (h0 : lt (neg p) a) (h1 : lt a p) (e : Real.sin a = mul t (Real.cos a)) : Real.arctan t = a := by
    (ha : ∀ p q, r (p + q) = add (r p) (r q)) (hm : ∀ p q, r (p * q) = mul (r p) (r q)) (q : ℚ) : (q : ℝ) = r q := by
    (hb : ∀ h : ℝ, |h| ≤ 1 / 2 → |f h - f 0 - h * a| ≤ 2 * (h * h)) : HasDerivAt f a 0 := by
    (hd : ∀ x, x ∈ Set.Icc a b → HasDerivWithinAt f (f' x) (Set.Icc a b) x) (hc : ContinuousOn f' (Set.Icc a b))
    (hF : ∀ x, x ∈ Set.Icc a b → HasDerivWithinAt F (f x) (Set.Icc a b) x) (hf : ContinuousOn f (Set.Icc a b)) :
    (hs : ∀ k, A (Nat.succ k) = add (A k) (f k)) (n : ℕ) : ∑ k ∈ Finset.range n, f k = A n := by
    (hs : ∀ n, w (Nat.succ n) = add (w n) one) (n : ℕ) : (n : ℝ) = w n := by
    (hs : ∀ x n, p x (Nat.succ n) = mul x (p x n)) (x : ℝ) (n : ℕ) : x ^ n = p x n := by
    (lt_eq : (fun x y : ℝ => x < y) = lt) (le_eq : (fun x y : ℝ => x ≤ y) = le)
    (mul_inv : ∀ x, ¬ x = zero → mul x (i x) = one) (inv_zero : i zero = zero) (x : ℝ) : x⁻¹ = i x := by
    (near : ∀ x m, le (neg m) x → le x m → le (add m m) one →
    (near_iff : ∀ u v, near u v ↔ le (size u) v) : Gauge rat pos near size := by
    (plus_succ : ∀ m n, plus m (Nat.succ n) = Nat.succ (plus m n)) (s : ℕ → ℝ) (y : ℝ) :
    (pythagoras : ∀ x, add (mul (s x) (s x)) (mul (c x) (c x)) = one)
    (Set.mem_inter hx (Metric.mem_closedBall_self (G.pos_of δ hδ).le))
    (Set.mem_inter hy (Metric.mem_closedBall.2 (G.near_abs.1 n)))
    (sin_add : ∀ x y, s (add x y) = add (mul (s x) (c y)) (mul (c x) (s y)))
    (x : ℝ) : e x = Real.exp x := by
    (x : ℝ) : HasDerivAt e (e x) x := by
    (z : ℝ) = add (w z.toNat) (neg (w (-z).toNat)) := by
    (ε : Q) (hε : pos ε) : ∃ δ, pos δ ∧ ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → near (y - x) (rat δ) →
    (∀ e, 0 < e → P e) ↔ ∀ ε, pos ε → P (rat ε) :=
    (∀ᶠ y in 𝓝[S] x, P y) ↔ ∃ δ, pos δ ∧ ∀ y, y ∈ S → near (y - x) (rat δ) → P y := by
    and_congr_right fun _ => forall₂_congr fun y _ => imp_congr (turn _ _ _) (turn _ _ _))
    c x = Real.cos x ∧ s x = Real.sin x := by
    const_of_hasDerivAt h1 x
    ContinuousOn f (Set.Icc a b) ↔ UniformContinuousOn f (Set.Icc a b) :=
    ContinuousOn f S ↔ ∀ x, x ∈ S → ∀ ε, pos ε → ∃ δ, pos δ ∧
    ContinuousWithinAt f S x ↔ ∀ ε, pos ε → ∃ δ, pos δ ∧ ∀ y, y ∈ S → near (y - x) (rat δ) → near (f y - f x) (rat ε) := by
    e 0 = 1 := by
    exact abs_le.1 k.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
    exact h
    exact h
    exact lt_of_le_of_lt (abs_le.2 (hM d)) (half_lt_self he)
    exact ⟨rat δ, G.pos_of δ hδ, fun x hx y hy n => (G.near_abs.1 (k x y hx hy (G.near_abs.2 n))).trans lt.le⟩
    exact ⟨δ, hδ, fun x y hx hy n => G.near_abs.2 (k x hx y hy ((G.near_abs.1 n).trans lt.le))⟩
    funext fun y => by rw [← T.cos_add, add_sub_cancel]
    funext fun y => by rw [← T.sin_add, add_sub_cancel]
    h2.congr_right (fun h => (sub_zero h).symm)
    HasDerivAt (fun y => f (y - x)) a x :=
    HasDerivAt e 1 0 := by
    HasDerivWithinAt f d S x ↔ ∀ ε, pos ε → ∃ δ, pos δ ∧
    hasDerivWithinAt_iff_isLittleO.trans Asymptotics.isLittleO_iff
    HasSum f y (SummationFilter.conditional ℕ) ↔ Tendsto A atTop (𝓝 y) := by
    HasSum f y ↔ Tendsto A atTop (𝓝 y) ∧ Summable f := by
    have := abs_le.1 hh
    have h := (exp_deriv e hadd hlow y).fun_mul (hasDerivAt_neg y).exp
    have h := (hc.fun_mul hc).fun_add (hs.fun_mul hs)
    have h0 : e y * Real.exp (-y) + e y * (Real.exp (-y) * -1) = 0 := by ring
    have h0 : ∀ u v w z : ℝ, (-w - -z) * (u - v) + (u - v) * (-w - -z)
    have hc := (T.cos_deriv y).fun_sub (Real.hasDerivAt_cos y)
    have hs := (T.sin_deriv y).fun_sub (Real.hasDerivAt_sin y)
    have k := hM (M + n) (Nat.le_add_right M n)
    induction n with
    IsLUB S m ↔ (∀ x, x ∈ S → le x m) ∧ ∀ c, (∀ x, x ∈ S → le x c) → le m c := by
    Metric.nhds_basis_closedBall.tendsto_right_iff
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨δ, hδ, k⟩ := h ε hε
    obtain ⟨δ, hδ, lt⟩ := G.below d hd
    Real.cos x = c x ∧ Real.sin x = s x := by
    Real.exp x = e x := by
    Real.injOn_cos ⟨zero_le_one.trans h0, h2.trans Real.two_le_pi⟩
    Real.rpow x y = Real.exp (mul y (Real.log x)) := by
    Real.sqrt x = s := by
    refine ⟨M, fun n => ?_⟩
    refine ⟨M, fun n hn => ?_⟩
    rw [h0] at h
    rw [h0] at h
    rw [Real.dist_eq, sub_eq_add_neg, hd, ← hp]
    rw [Real.dist_eq, sub_eq_add_neg, ← hp] at k
    Summable f ↔ ∃ z, Tendsto B atTop (𝓝 z) := by
    Tendsto s atTop (𝓝 y) ↔ ∀ e, lt zero e → ∃ M, ∀ n,
    UniformContinuousOn f S ↔ ∀ ε, pos ε → ∃ δ, pos δ ∧
    | succ n ih => exact (plus_succ m n).trans (congrArg Nat.succ ih)
    | zero => exact plus_zero m
    |s x - x| ≤ x * x := by
    |s x| ≤ |x + x| := by
    ∫ x in a..b, f x = F b - F a :=
  (continuousWithinAt_univ f x).symm
  add_eq : (fun x y : ℝ => x + y) = add
  below : ∀ e, 0 < e → ∃ q, pos q ∧ rat q < e
  by_cases h : x = 0
  cos_add : ∀ x y, c (x + y) = c x * c y + -(s x * s y)
  exact (eq_exp e exp_add lower x).symm
  exact (eq_ratCast (RingHom.mk' ⟨⟨r, h1⟩, hm⟩ ha) q).symm
  exact (mul_inv_eq_one₀ (Real.exp_ne_zero x)).1 h2
  exact (mul_left_cancel₀ h3 ((mul_one _).trans h1)).symm
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h)).2 ⟨h, k.trans_eq (Nat.cast_succ n)⟩
  exact (Real.rpow_def_of_pos h y).trans (congrArg Real.exp (mul_comm _ _))
  exact abs_eq_max_neg.trans (e x (-x))
  exact abs_le.2 h
  exact abs_le.2 ⟨by linarith, by linarith⟩
  exact abs_nonpos_iff.1 h
  exact e.symm
  exact exists_congr fun z => hasSum_iff_tendsto_nat_of_nonneg (fun k => abs_nonneg (f k)) z
  exact forall₂_congr fun x _ => (continuousWithinAt_iff G f S x).trans (forall₂_congr fun ε _ => exists_congr fun δ =>
  exact forall₂_congr fun ε _ => (G.eventually S x _).trans
  exact forall₂_congr fun ε _ => (G.eventually S x _).trans
  exact h
  exact h1
  exact h1
  exact h1
  exact h1.trans h2
  exact hb h hh.le
  exact IsLUB.csSup_eq ⟨above, least⟩ some
  exact le_antisymm ((h x y _).2 (le_min_iff.1 le_rfl)) (le_min_iff.2 ((h x y _).1 le_rfl))
  exact le_antisymm (max_le_iff.2 ((h x y _).1 le_rfl)) ((h x y _).2 (max_le_iff.1 le_rfl))
  exact le_of_mul_le_mul_right (le_trans a3 (le_trans (le_add_of_nonneg_right a4) a5.ge)) a6
  exact Set.mem_Icc
  exact sub_eq_add_neg x y
  exact tendsto_map'_iff
  exact ⟨(add_zero 0).symm.trans (zero_add zero), (mul_one 1).symm.trans (one_mul one), rfl, rfl, neg_eq, lt_eq, le_eq⟩
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  exact ⟨fun h => ⟨h.tendsto_sum_nat, h.summable⟩, fun h => h.2.hasSum_iff_tendsto_nat.2 h.1⟩
  exact ⟨h.1.symm, h.2.symm⟩
  exact ⟨pos_of, below, size_eq, near_iff⟩
  exact ⟨sub_eq_zero.1 h3.1, sub_eq_zero.1 h3.2⟩
  exact ⟨δ, hδ, fun y hS hy => h ((G.near_abs.1 hy).trans_lt lt) hS⟩
  HasDerivAt.comp_sub_const x x (by rw [sub_self]; exact hd)
  hasDerivWithinAt_univ.symm
  have a1 : e h * e (-h) = 1 := by rw [← hadd, add_neg_cancel, exp_zero' e hadd hlow]
  have a2 : 0 ≤ e h := le_trans (by linarith) (hlow h)
  have a3 : e h * (1 + -h) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (hlow (-h)) a2) a1.le
  have a4 : 0 ≤ (h * h) * (1 - 2 * h) := mul_nonneg (mul_self_nonneg h) (by linarith)
  have a5 : (1 + h + 2 * (h * h)) * (1 + -h) = 1 + (h * h) * (1 - 2 * h) := by ring
  have a6 : 0 < 1 + -h := by linarith
  have b1 := exp_upper e hadd hlow h (abs_le.1 hh).1 (abs_le.1 hh).2
  have b2 := hlow h
  have b3 : 0 ≤ e h - 1 - h := by linarith
  have c : Convex ℝ (Set.Icc a b ∩ Metric.closedBall x (rat δ)) := (convex_Icc a b).inter (convex_closedBall x (rat δ))
  have e : f y - y * f' x - (f x - x * f' x) = f y - f x - (y - x) * f' x := by ring
  have e := max_eq O m h
  have e' : s * s = max x 0 := e.trans k.symm
  have h : ContinuousWithinAt f S x ↔ ∀ e, 0 < e → ∀ᶠ y in 𝓝[S] x, |f y - f x| ≤ e :=
  have h : HasDerivWithinAt f d S x ↔ ∀ e, 0 < e → ∀ᶠ y in 𝓝[S] x, |f y - f x - (y - x) * d| ≤ e * |y - x| :=
  have h : p = Real.pi / 2 :=
  have h : p = Real.pi / 2 := (add_self_div_two p).symm.trans (congrArg (· / 2) hp.symm)
  have h : p = Real.pi / 2 := (add_self_div_two p).symm.trans (congrArg (· / 2) hp.symm)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc a b ∩ Metric.closedBall x (rat δ))
  have h := T.near x |x| (neg_abs_le x) (le_abs_self x) (by linarith)
  have h := T.near_abs 0 (by rw [abs_zero]; exact one_half_pos.le)
  have h := Trig.eq_cos_sin ⟨sin_add, cos_add, pythagoras, near⟩ x
  have h0 : |h / 2| ≤ 1 / 2 := by
  have h1 : ∀ y, HasDerivAt (fun y => (c y - Real.cos y) * (c y - Real.cos y)
  have h1 : ∀ y, HasDerivAt (fun y => e y * Real.exp (-y)) 0 y := fun y => by
  have h1 := ((hasDerivAt_shift T.cos_deriv_zero x).const_mul (c x)).fun_add
  have h1 := ((hasDerivAt_shift T.cos_deriv_zero x).const_mul (s x)).fun_add
  have h1 := (hasDerivAt_shift (exp_deriv_zero e hadd hlow) x).const_mul (e x)
  have h1 := abs_le_iff_mul_self_le.1 (T.abs_sin_le (h / 2) h0)
  have h1 := hadd 0 0
  have h1 := T.cos_add 0 0
  have h1 := T.near_abs h hh
  have h1 := T.near_abs x hx
  have h2 : (c x - Real.cos x) * (c x - Real.cos x) + (s x - Real.sin x) * (s x - Real.sin x)
  have h2 : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h : ℝ => h := Asymptotics.isLittleO_pow_id Nat.one_lt_two
  have h2 : (fun y => c x * c (y - x) + -(s x * s (y - x))) = c :=
  have h2 : (fun y => e x * e (y - x)) = e := funext fun y => by rw [← hadd, add_sub_cancel]
  have h2 : (fun y => s x * c (y - x) + c x * s (y - x)) = s :=
  have h2 : e x * Real.exp (-x) = e 0 * Real.exp (-0) := const_of_hasDerivAt h1 x
  have h2 : p ≤ 2 := le_of_le_of_eq h1 one_add_one_eq_two
  have h2 : |s x| - |x| ≤ |s x - x| := abs_sub_abs_le_abs_sub _ _
  have h2 := hlow 0
  have h2 := mul_self_nonneg h
  have h2 := T.cos_add (h / 2) (h / 2)
  have h2 := T.pyth 0
  have h3 : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h : ℝ => h - 0 :=
  have h3 : e 0 ≠ 0 := (lt_of_lt_of_le one_pos h2).ne'
  have h3 : |x| * |x| ≤ |x| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)
  have h3 := mul_self_add_mul_self_eq_zero.1 h2
  have h3 := T.pyth (h / 2)
  have h4 := mul_self_nonneg (s (h / 2))
  have hp : (0 : ℝ) < 1 / 2 := one_half_pos
  have hp : ∀ m n, plus m n = m + n := fun m n => by
  have k := fun h => tan_eq O a t h e.symm
  have k := max_eq O m h x zero
  have turn : ∀ u v e, near (u - v) e ↔ near (v - u) e := fun u v e => by rw [G.near_abs, G.near_abs, abs_sub_comm]
  induction n with
  induction n with
  induction n with
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h (fun x hx => (hF x hx).continuousWithinAt)
  is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv) x 0
  le_eq : (fun x y : ℝ => x ≤ y) = le
  linarith
  linarith
  linarith
  lt_eq : (fun x y : ℝ => x < y) = lt
  mul_eq : (fun x y : ℝ => x * y) = mul
  near : ∀ x m, -m ≤ x → x ≤ m → m + m ≤ 1 → -(m * m) ≤ s x + -x ∧ s x + -x ≤ m * m
  near_iff : ∀ u v, near u v ↔ size u ≤ v
  neg_eq : (fun x : ℝ => -x) = neg
  obtain rfl : o = 1 := (one_mul o).symm.trans (ho 1)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain ⟨δ, hδ, k⟩ := (uniformContinuousOn_iff G f' _).1 ((continuousOn_Icc_iff f' a b).1 hc) ε hε
  obtain ⟨δ, hδ, lt⟩ := G.below e he
  one_eq : (1 : ℝ) = one
  pos_of : ∀ q, pos q → 0 < rat q
  pyth : ∀ x, s x * s x + c x * c x = 1
  rcases le_total x 0 with l | l
  refine (Metric.eventually_nhds_iff.2 ⟨1 / 2, hp, fun h hh => ?_⟩)
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 2 ?_) h3
  refine HasDerivAt.of_isLittleO ?_
  refine hasDerivAt_of_sq c 0 (fun h hh => ?_)
  refine hasDerivAt_of_sq e 1 (fun h hh => ?_)
  refine hasDerivAt_of_sq s 1 (fun h hh => ?_)
  refine Metric.tendsto_atTop.trans ⟨fun h e he => ?_, fun h e he => ?_⟩
  refine Metric.uniformContinuousOn_iff_le.trans ⟨fun h ε hε => ?_, fun h e he => ?_⟩
  refine ⟨fun ⟨e, he, h⟩ => ?_, fun ⟨δ, hδ, h⟩ => ⟨rat δ, G.pos_of δ hδ, fun y hy hS => h y hS (G.near_abs.2 hy.le)⟩⟩
  refine ⟨δ, hδ, fun x y hx hy n => ?_⟩
  rw [abs_mul_abs_self, mul_one] at h3
  rw [abs_mul_abs_self, ← sub_eq_add_neg] at h
  rw [add_halves] at h1 h2
  rw [add_zero, neg_zero, add_zero] at h1
  rw [add_zero] at h1 h2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  rw [exp_zero' e hadd hlow, mul_one, abs_of_nonneg b3]
  rw [exp_zero' e hadd hlow, neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at h2
  rw [G.near_abs, ← G.size_eq, ← e]
  rw [G.near_iff, G.size_eq]
  rw [h, add_halves]
  rw [h, G.small fun e e' l k => k.mono fun y m => m.trans (mul_le_mul_of_nonneg_right l.le (abs_nonneg _))]
  rw [h, G.small fun e e' l k => k.mono fun y m => m.trans l.le]
  rw [h2, mul_one] at h1
  rw [h2, mul_zero, mul_one, zero_add] at h1
  rw [h2, mul_zero, mul_one, zero_add] at h1
  rw [h] at h0 h1
  rw [h] at h0 h1
  rw [Real.dist_eq, sub_zero] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, smul_eq_mul, abs_of_nonneg (sq_nonneg h), pow_two]
  rw [Real.tan_eq_sin_div_cos, div_eq_iff h]
  rw [sub_zero, mul_zero] at h
  rw [T.cos_zero, mul_zero, sub_zero]
  rw [T.cos_zero, T.sin_zero, Real.cos_zero, Real.sin_zero, sub_self, sub_self, mul_zero, add_zero] at h2
  rw [T.sin_zero, mul_zero] at h1 h2
  rw [T.sin_zero, sub_zero, mul_one]
  rw [zero_add] at h2
  rw [← e, Real.arcsin_sin h0 h1]
  rw [← e, Real.log_exp]
  rw [← funext hA, HasSum, SummationFilter.conditional_filter_eq_map_range]
  rw [← funext hA]
  rw [← funext hB, ← funext G.size_eq, ← summable_abs_iff]
  rw [← hw, ← hw, ← sub_eq_add_neg, ← Int.cast_natCast z.toNat, ← Int.cast_natCast (-z).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]
  rw [← hw] at h k
  rw [← k (Real.cos_pos_of_mem_Ioo ⟨h0, h1⟩).ne', Real.arctan_tan h0 h1]
  rw [← Real.sqrt_mul_self h0, e']
  rw [← two_mul, abs_mul, abs_two]
  show (z : ℝ) = w z.toNat + -w (-z).toNat
  show Real.pi = p + p
  sin_add : ∀ x y, s (x + y) = s x * c y + c x * s y
  size_eq : ∀ u, |u| = size u
  subst add_eq mul_eq
  zero_eq : (0 : ℝ) = zero
  | succ n ih => exact (Finset.sum_range_succ f n).trans ((congrArg (· + f n) ih).trans (hs n).symm)
  | succ n ih => exact (Nat.cast_succ n).trans ((congrArg (· + 1) ih).trans (hs n).symm)
  | succ n ih => exact (pow_succ' x n).trans ((congrArg (x * ·) ih).trans (hs x n).symm)
  | zero => exact (Finset.sum_range_zero f).trans h0.symm
  | zero => exact (pow_zero x).trans (h0 x).symm
  | zero => exact Nat.cast_zero.trans h0.symm
  · exact (eq_inv_of_mul_eq_one_right (mul_inv x h)).symm
  · obtain ⟨d, hd, k⟩ := h _ (G.pos_of ε hε)
  · obtain ⟨M, hM⟩ := h (e / 2) (half_pos he)
  · obtain ⟨M, hM⟩ := h e he
  · obtain ⟨ε, hε, lt⟩ := G.below e he
  · rw [h, inv_zero, _root_.inv_zero]
  · rw [max_eq_left l]
  · rw [max_eq_right l, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos l]
  ⟨fun h ε hε => h _ (G.pos_of ε hε), fun h e he => (G.below e he).elim fun ε k => more _ _ k.2 (h ε k.1)⟩
  ⟨isCompact_Icc.uniformContinuousOn_of_continuous, UniformContinuousOn.continuousOn⟩
-- Copyright 2026 Anthropic PBC
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
-- SPDX-License-Identifier: Apache-2.0
/-! ### Continuity, derivatives, integrals and series, with each ε and δ from a family `rat` of positive reals that come near 0 -/
/-! ### Over bare operations -/
/-! Mathlib's functions on ℝ, each as the only one with a short list of properties. Link.Real gives the functions of antt's
/-- `near u v` says that the size of u is at most v. -/
/-- A continuous derivative on a closed interval has one δ for all points. -/
/-- The laws of a cosine and a sine on the reals. -/
/-- These are Mathlib's operations on ℝ. -/
end RealLink
import Mathlib
library `reals` and their facts, so the two are equal. The facts are stated over bare operations that `Ops` says are Mathlib's. -/
namespace RealLink
open Filter Topology
structure Gauge {Q : Type} (rat : Q → ℝ) (pos : Q → Prop) (near : ℝ → ℝ → Prop) (size : ℝ → ℝ) : Prop where
structure Ops (zero one : ℝ) (add mul : ℝ → ℝ → ℝ) (neg : ℝ → ℝ) (lt le : ℝ → ℝ → Prop) : Prop where
structure Trig (c s : ℝ → ℝ) : Prop where
theorem abs_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
theorem arcsin_eq (O : Ops zero one add mul neg lt le) (p : ℝ) (hp : Real.pi = add p p) (s a : ℝ)
theorem arctan_eq (O : Ops zero one add mul neg lt le) (p : ℝ) (hp : Real.pi = add p p) (t a : ℝ)
theorem const_of_hasDerivAt {g : ℝ → ℝ} (hg : ∀ x, HasDerivAt g 0 x) (x : ℝ) : g x = g 0 :=
theorem continuousAt_iff (f : ℝ → ℝ) (x : ℝ) : ContinuousAt f x ↔ ContinuousWithinAt f Set.univ x :=
theorem continuousOn_Icc_iff (f : ℝ → ℝ) (a b : ℝ) :
theorem continuousOn_iff (G : Gauge rat pos near size) (f : ℝ → ℝ) (S : Set ℝ) :
theorem continuousSMul : ContinuousSMul ℝ ℝ := inferInstance
theorem continuousWithinAt_iff (G : Gauge rat pos near size) (f : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :
theorem cos_sin_eq (O : Ops zero one add mul neg lt le) (c s : ℝ → ℝ)
theorem deriv_eq (f : ℝ → ℝ) (d x : ℝ) (h : HasDerivAt f d x) : deriv f x = d := h.deriv
theorem eq_exp (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
theorem exp_deriv (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
theorem exp_deriv_zero (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x) :
theorem exp_eq (O : Ops zero one add mul neg lt le) (e : ℝ → ℝ)
theorem exp_upper (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
theorem exp_zero' (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x) :
theorem floor_eq (O : Ops zero one add mul neg lt le) (w : ℕ → ℝ) (hw : ∀ n : ℕ, (n : ℝ) = w n) (x : ℝ) (n : ℕ)
theorem gauge (O : Ops zero one add mul neg lt le) (pos_of : ∀ q, pos q → lt zero (rat q))
theorem Gauge.eventually (G : Gauge rat pos near size) (S : Set ℝ) (x : ℝ) (P : ℝ → Prop) :
theorem Gauge.near_abs (G : Gauge rat pos near size) {u v : ℝ} : near u v ↔ |u| ≤ v := by
theorem Gauge.small (G : Gauge rat pos near size) {P : ℝ → Prop} (more : ∀ e e', e < e' → P e → P e') :
theorem hasDerivAt_iff (f : ℝ → ℝ) (d x : ℝ) : HasDerivAt f d x ↔ HasDerivWithinAt f d Set.univ x :=
theorem hasDerivAt_of_sq (f : ℝ → ℝ) (a : ℝ)
theorem hasDerivAt_shift {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0) (x : ℝ) :
theorem hasDerivWithinAt_iff (G : Gauge rat pos near size) (f : ℝ → ℝ) (d : ℝ) (S : Set ℝ) (x : ℝ) :
theorem hasSum_conditional_iff (f A : ℕ → ℝ) (hA : ∀ n, ∑ k ∈ Finset.range n, f k = A n) (y : ℝ) :
theorem hasSum_iff (f A : ℕ → ℝ) (hA : ∀ n, ∑ k ∈ Finset.range n, f k = A n) (y : ℝ) :
theorem intCast_eq (O : Ops zero one add mul neg lt le) (w : ℕ → ℝ) (hw : ∀ n : ℕ, (n : ℝ) = w n) (z : ℤ) :
theorem integral_eq (F f : ℝ → ℝ) (a b : ℝ) (h : a ≤ b)
theorem inv_eq (O : Ops zero one add mul neg lt le) (i : ℝ → ℝ)
theorem isLUB_iff (O : Ops zero one add mul neg lt le) (S : Set ℝ) (m : ℝ) :
theorem log_eq (x y : ℝ) (e : Real.exp y = x) : Real.log x = y := by
theorem max_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
theorem mem_Icc (O : Ops zero one add mul neg lt le) (a b x : ℝ) : x ∈ Set.Icc a b ↔ le a x ∧ le x b := by
theorem mem_univ (x : ℝ) : x ∈ Set.univ := Set.mem_univ x
theorem min_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
theorem natCast_eq (O : Ops zero one add mul neg lt le) (w : ℕ → ℝ) (h0 : w Nat.zero = zero)
theorem one_eq (O : Ops zero one add mul neg lt le) : (1 : ℝ) = one := O.one_eq
theorem ops (add_eq : (fun x y : ℝ => x + y) = add) (mul_eq : (fun x y : ℝ => x * y) = mul) (neg_eq : (fun x : ℝ => -x) = neg)
theorem pi_eq (O : Ops zero one add mul neg lt le) (p : ℝ) (h0 : le one p) (h1 : le p (add one one))
theorem pow_eq (O : Ops zero one add mul neg lt le) (p : ℝ → ℕ → ℝ) (h0 : ∀ x, p x Nat.zero = one)
theorem ratCast_eq (O : Ops zero one add mul neg lt le) (r : ℚ → ℝ) (o : ℚ) (ho : ∀ q, q * o = q) (h1 : r o = one)
theorem rpow_eq (O : Ops zero one add mul neg lt le) (x y : ℝ) (h : lt zero x) :
theorem sqrt_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
theorem sSup_eq (O : Ops zero one add mul neg lt le) (S : Set ℝ) (m : ℝ) (some : ∃ x, x ∈ S)
theorem sub_eq (O : Ops zero one add mul neg lt le) (x y : ℝ) : x - y = add x (neg y) := by
theorem sum_eq (O : Ops zero one add mul neg lt le) (f A : ℕ → ℝ) (h0 : A Nat.zero = zero)
theorem summable_iff (G : Gauge rat pos near size) (f B : ℕ → ℝ) (hB : ∀ n, ∑ k ∈ Finset.range n, size (f k) = B n) :
theorem tan_eq (O : Ops zero one add mul neg lt le) (x t : ℝ) (h : ¬ Real.cos x = zero)
theorem tendsto_iff (O : Ops zero one add mul neg lt le) (plus : ℕ → ℕ → ℕ) (plus_zero : ∀ m, plus m Nat.zero = m)
theorem Trig.abs_sin_le {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) (hx : |x| ≤ 1 / 2) :
theorem Trig.cos_deriv {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) : HasDerivAt c (-s x) x := by
theorem Trig.cos_deriv_zero {c s : ℝ → ℝ} (T : Trig c s) : HasDerivAt c 0 0 := by
theorem Trig.cos_zero {c s : ℝ → ℝ} (T : Trig c s) : c 0 = 1 := by
theorem Trig.eq_cos_sin {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) :
theorem Trig.near_abs {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) (hx : |x| ≤ 1 / 2) :
theorem Trig.sin_deriv {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) : HasDerivAt s (c x) x := by
theorem Trig.sin_deriv_zero {c s : ℝ → ℝ} (T : Trig c s) : HasDerivAt s 1 0 := by
theorem Trig.sin_zero {c s : ℝ → ℝ} (T : Trig c s) : s 0 = 0 := by
theorem tsum_eq (f : ℕ → ℝ) (y : ℝ) (h : HasSum f y) : ∑' k, f k = y := h.tsum_eq
theorem uniform_deriv (G : Gauge rat pos near size) (f f' : ℝ → ℝ) (a b : ℝ)
theorem uniformContinuousOn_iff (G : Gauge rat pos near size) (f : ℝ → ℝ) (S : Set ℝ) :
theorem zero_eq (O : Ops zero one add mul neg lt le) : (0 : ℝ) = zero := O.zero_eq
variable {Q : Type} {rat : Q → ℝ} {pos : Q → Prop} {near : ℝ → ℝ → Prop} {size : ℝ → ℝ}
variable {zero one : ℝ} {add mul : ℝ → ℝ → ℝ} {neg : ℝ → ℝ} {lt le : ℝ → ℝ → Prop}
