





















































































































          (congrArg φ (off n _ x y hy.1 hy.2 hn).2).trans I.map_zero⟩)
          + -((Real.sin (t * Real.log (k + 1)) : ℝ) : ℂ) * Complex.I) := by
          I.map_mul, hl]) Al)
          I.map_mul, I.map_mul, hl, ← sub_eq_add_neg]) Bl))
        (((Real.cos (t * Real.log (k + 1)) : ℝ) : ℂ)
        ((hi zero).2 rfl) mul_add ⟨zero, one, zero_ne_one⟩)
        (add (mul (a (Nat.succ k)) (cos (mul t (lg k)))) (mul (b (Nat.succ k)) (sin (mul t (lg k))))))) →
        (add (mul (a (Nat.succ k)) (cos (mul t (lg k)))) (mul (b (Nat.succ k)) (sin (mul t (lg k))))))) →
        (add (mul (b (Nat.succ k)) (cos (mul t (lg k)))) (neg (mul (a (Nat.succ k)) (sin (mul t (lg k)))))))) →
        (add (mul (b (Nat.succ k)) (cos (mul t (lg k)))) (neg (mul (a (Nat.succ k)) (sin (mul t (lg k)))))))) →
        (fun x => (add_comm zero x).trans (add_zero x)) (fun x => (add_comm (neg x) x).trans (add_neg x))
        exact h)
        exact h)
        fun h => hn.2 ⟨I.inj (h.1.trans I.map_one.symm), I.inj (h.2.trans I.map_zero.symm)⟩⟩)
        have h := congrArg φ (am m n)
        have h := congrArg φ (bm m n)
        mul_assoc mul_comm (fun x => (mul_comm one x).trans (mul_one x)) (fun x => (hi x).1)
        rw [hm, I.map_add, I.map_mul, I.map_mul] at h
        rw [hm, I.map_add, I.map_neg, I.map_mul, I.map_mul, ← sub_eq_add_neg] at h
        rw [I.map_mul, I.map_add, I.map_mul, I.map_mul, he, (ht _).1, (ht _).2, I.map_neg, I.map_mul,
        rw [I.map_mul, I.map_add, I.map_neg, I.map_mul, I.map_mul, he, (ht _).1, (ht _).2, I.map_neg,
        rw [I.map_mul, I.map_mul, I.map_sign s0 ss, he, (ht _).1, I.map_neg, I.map_mul, I.map_mul, hl]) Al)
        rw [I.map_mul, I.map_mul, I.map_sign s0 ss, he, (ht _).2, I.map_neg, I.map_mul, I.map_mul, hl]) Bl))
        ⟨(congrArg φ (off n _ x y hy.1 hy.2 hn).1).trans I.map_zero,
      ((-(σ * Real.log (k + 1)) : ℝ) : ℂ) + (-((t * Real.log (k + 1) : ℝ) : ℂ)) * Complex.I := by
      ((congrArg φ a1).trans I.map_one) ((congrArg φ b1).trans I.map_zero)
      ((e * (x * c + y * s) : ℝ) : ℂ) + ((e * (y * c - x * s) : ℝ) : ℂ) * Complex.I := by
      ((I.map_le _ _).2 (by rw [I.map_add, I.right, I.map_one]; exact h3))
      ((I.map_le _ _).2 (by rw [I.right, I.right]; exact h2))
      ((Real.exp (-(σ * Real.log (k + 1))) : ℝ) : ℂ) *
      ((x : ℂ) + (y : ℂ) * Complex.I) * ((z : ℂ) + (w : ℂ) * Complex.I) := by
      ((∑ k ∈ range M, A k : ℝ) : ℂ) + ((∑ k ∈ range M, B k : ℝ) : ℂ) * c := by
      (-1 : ℝ) ^ k * (Real.exp (-(σ * Real.log (k + 1))) * Real.cos (t * Real.log (k + 1)))) atTop (𝓝 0))
      (-1 : ℝ) ^ k * (Real.exp (-(σ * Real.log (k + 1))) * Real.sin (t * Real.log (k + 1)))) atTop (𝓝 0)) :
      (@Field.ofMinimalAxioms R ⟨add⟩ ⟨mul⟩ ⟨neg⟩ ⟨i⟩ ⟨zero⟩ ⟨one⟩ add_assoc
      (a (k + 1) * Real.cos (t * Real.log (k + 1)) + b (k + 1) * Real.sin (t * Real.log (k + 1)))) atTop (𝓝 0))
      (b (k + 1) * Real.cos (t * Real.log (k + 1)) - a (k + 1) * Real.sin (t * Real.log (k + 1)))) atTop (𝓝 0)) :
      (fun m n => by
      (fun m n => by
      (fun n => congrArg φ ((congrArg a (hp n N).symm).trans (ap n)))
      (fun n => congrArg φ ((congrArg b (hp n N).symm).trans (bp n)))
      (fun n hn => (gcd_split hm n N).elim fun x hx => hx.elim fun y hy =>
      (fun u hu => (differentiableAt_riemannZeta hu).differentiableWithinAt) isOpen_compl_singleton
      (fun u hu => (ZMod.differentiableAt_LFunction _ u (Or.inl hu)).differentiableWithinAt)
      (I.tendsto hp A0 As (fun k => by
      (I.tendsto hp A0 As (fun k => by
      (I.tendsto hp B0 Bs (fun k => by
      (I.tendsto hp B0 Bs (fun k => by
      (im_point _ _).symm.trans (congrArg Complex.im e)⟩
      (le_of_lt (mem_ball_zero_iff.mp hw.2)))).analyticOnNhd (series_open δ R)
      (linOrd le le_refl le_trans le_antisymm le_total) add_le_add mul_nonneg lub
      (LSeries (fun n : ℕ => Φ (n : ZMod N)) s) :=
      (lt_of_lt_of_eq Nat.one_lt_ofNat Complex.rank_real_complex.symm) _).isPreconnected
      (np.elim fun n hn => ⟨n, (gcd_split hm n N).elim fun x hx => hx.elim fun y hy => hn.1 _ x y hy.1 hy.2,
      (RingHom.injective _)).le_iff_le).symm⟩
      (series_of_one_lt Φ hw)) hsU
      (tendsto_LFunction χ (MulChar.sum_eq_zero_of_ne_one hne) hs0) hA hB
      ({w : ℂ | s.re / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 3)) :=
      (φ σ) (φ t) (I.pos h0) (I.lt_one h1)
      (∀ e, ¬ le e zero → ∃ M, ∀ n, le (neg e) (A (plus M n)) ∧ le (A (plus M n)) e) →
      (∀ e, ¬ le e zero → ∃ M, ∀ n, le (neg e) (A (plus M n)) ∧ le (A (plus M n)) e) →
      (∀ e, ¬ le e zero → ∃ M, ∀ n, le (neg e) (A (plus M n)) ∧ le (A (plus M n)) e) →
      (∀ e, ¬ le e zero → ∃ M, ∀ n, le (neg e) (A (plus M n)) ∧ le (A (plus M n)) e) →
      (∀ e, ¬ le e zero → ∃ M, ∀ n, le (neg e) (B (plus M n)) ∧ le (B (plus M n)) e) →
      (∀ e, ¬ le e zero → ∃ M, ∀ n, le (neg e) (B (plus M n)) ∧ le (B (plus M n)) e) →
      (∀ e, ¬ le e zero → ∃ M, ∀ n, le (neg e) (B (plus M n)) ∧ le (B (plus M n)) e) →
      (∀ e, ¬ le e zero → ∃ M, ∀ n, le (neg e) (B (plus M n)) ∧ le (B (plus M n)) e) →
      (∀ m n, a (times m n) = add (mul (a m) (a n)) (neg (mul (b m) (b n)))) →
      (∀ m n, a (times m n) = add (mul (a m) (a n)) (neg (mul (b m) (b n)))) →
      (∀ m n, b (times m n) = add (mul (a m) (b n)) (mul (b m) (a n))) →
      (∀ m n, b (times m n) = add (mul (a m) (b n)) (mul (b m) (a n))) →
      (∀ n d x y, n = times d x → N = times d y → ¬ d = Nat.succ Nat.zero → a n = zero ∧ b n = zero) →
      (∀ n d x y, n = times d x → N = times d y → ¬ d = Nat.succ Nat.zero → a n = zero ∧ b n = zero) →
      (∀ n, a (plus n N) = a n) → (∀ n, b (plus n N) = b n) →
      (∀ n, a (plus n N) = a n) → (∀ n, b (plus n N) = b n) →
      (∃ n, (∀ d x y, n = times d x → N = times d y → d = Nat.succ Nat.zero) ∧ ¬ (a n = one ∧ b n = zero)) →
      (∃ n, (∀ d x y, n = times d x → N = times d y → d = Nat.succ Nat.zero) ∧ ¬ (a n = one ∧ b n = zero)) →
      (𝓝 (ZMod.LFunction Φ s)) := by
      (𝓝 (ZMod.LFunction Φ s)) := by
      (𝓝 (∑' n, series_term a n s)) := by
      + ((u - v) * (w - z) + (w - z) * (u - v)) = 0 := fun u v w z => by ring
      + (s y - Real.sin y) * (s y - Real.sin y)) 0 y := fun y => by
      = (c 0 - Real.cos 0) * (c 0 - Real.cos 0) + (s 0 - Real.sin 0) * (s 0 - Real.sin 0) :=
      a (Nat.succ Nat.zero) = one → b (Nat.succ Nat.zero) = zero →
      a (Nat.succ Nat.zero) = one → b (Nat.succ Nat.zero) = zero →
      A Nat.zero = zero → (∀ k, A (Nat.succ k) = add (A k) (mul (exp (neg (mul σ (lg k))))
      A Nat.zero = zero → (∀ k, A (Nat.succ k) = add (A k) (mul (exp (neg (mul σ (lg k))))
      A Nat.zero = zero → (∀ k, A (Nat.succ k) = add (A k) (mul (sign k) (mul (exp (neg (mul σ (lg k)))) (cos (mul t (lg k)))))) →
      A Nat.zero = zero → (∀ k, A (Nat.succ k) = add (A k) (mul (sign k) (mul (exp (neg (mul σ (lg k)))) (cos (mul t (lg k)))))) →
      add σ σ = one :=
      add σ σ = one :=
      add σ σ = one) := by
      add σ σ = one) ∧
      B Nat.zero = zero → (∀ k, B (Nat.succ k) = add (B k) (mul (exp (neg (mul σ (lg k))))
      B Nat.zero = zero → (∀ k, B (Nat.succ k) = add (B k) (mul (exp (neg (mul σ (lg k))))
      B Nat.zero = zero → (∀ k, B (Nat.succ k) = add (B k) (mul (sign k) (mul (exp (neg (mul σ (lg k)))) (sin (mul t (lg k)))))) →
      B Nat.zero = zero → (∀ k, B (Nat.succ k) = add (B k) (mul (sign k) (mul (exp (neg (mul σ (lg k)))) (sin (mul t (lg k)))))) →
      Complex.ofReal_one, Complex.ofReal_ofNat]
      exact e'.symm
      exact h1) (φ x)
      fun h => (inv x h).elim fun y hy => ⟨y, fun _ => hy, fun h' => (h h').elim⟩
      fun n => series_term_bound hC hs n le_rfl le_rfl
      have e' := hχ n
      have h1 := (I.map_le _ _).1 (exp_lower (ψ a))
      have hu := (ZMod.isUnit_iff_coprime x.val N).mpr hc
      isOpen_compl_singleton
      le (neg (mul m m)) (add (sin x) (neg x)) ∧ le (add (sin x) (neg x)) (mul m m)) :
      le (neg (mul m m)) (add (sin x) (neg x)) ∧ le (add (sin x) (neg x)) (mul m m)) :
      rw [Complex.ofReal_re]; linarith
      rw [h, MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hn)] at e'
      rw [I.map_add, I.map_one, I.right] at h1
      rw [Nat.add_right_comm n N 1, Nat.cast_add (n + 1) N, ZMod.natCast_self, add_zero]
      rwa [ZMod.natCast_zmod_val] at hu)
      sign Nat.zero = one → (∀ k, sign (Nat.succ k) = mul (neg one) (sign k)) →
      sign Nat.zero = one → (∀ k, sign (Nat.succ k) = mul (neg one) (sign k)) →
      sum_range_succ (fun k => (∑ i ∈ range (k + 1), a i) * (e k - e (k + 1))), sum_range_succ a M]
      ¬ le σ zero → ¬ le one σ →
      ¬ le σ zero → ¬ le one σ →
      ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
      ∃ m, (∀ x, S x → le x m) ∧ ∀ c, (∀ x, S x → le x c) → le m c)
      ∃ m, (∀ x, S x → le x m) ∧ ∀ c, (∀ x, S x → le x c) → le m c) :
      ∃ m, (∀ x, S x → x ≤ m) ∧ ∀ c, (∀ x, S x → x ≤ c) → m ≤ c)
      ∃ m, (∀ x, S x → x ≤ m) ∧ ∀ c, (∀ x, S x → x ≤ c) → m ≤ c) :
      ∃ m, (∀ x, S x → x ≤ m) ∧ ∀ c, (∀ x, S x → x ≤ c) → m ≤ c) : Archimedean K := by
      ∑ k ∈ range M, (∑ i ∈ range (k + 1), a i) * (e k - e (k + 1)) + (∑ i ∈ range M, a i) * e M := by
    (((ConditionallyCompleteLinearOrderedField.inducedOrderRingHom K ℝ).monotone'.strictMono_of_injective
    ((convex_halfSpace_re_gt (s.re / 2)).inter (convex_ball 0 (‖s‖ + 3))).isPreconnected
    ((exists_rat_lt y).elim fun q h => ⟨_, low q h⟩) ((exists_rat_gt y).elim fun q h => ⟨_, up q h⟩)
    ((hasDerivAt_shift T.sin_deriv_zero x).const_mul (c x))
    ((hasDerivAt_shift T.sin_deriv_zero x).const_mul (s x)).fun_neg
    ((k + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
    ((x * z - y * w : ℝ) : ℂ) + ((x * w + y * z : ℝ) : ℂ) * Complex.I =
    ((x : ℂ) + (y : ℂ) * Complex.I) * ((e : ℂ) * ((c : ℂ) + -(s : ℂ) * Complex.I)) =
    (a_mul : ∀ m n, a (m * n) = a m * a n - b m * b n) (b_mul : ∀ m n, b (m * n) = a m * b n + b m * a n)
    (a_one : a 1 = 1) (b_one : b 1 = 0)
    (a_per : ∀ n, a (n + N) = a n) (b_per : ∀ n, b (n + N) = b n)
    (add_assoc : ∀ x y z, add (add x y) z = add x (add y z)) (add_comm : ∀ x y, add x y = add y x)
    (add_assoc : ∀ x y z, add (add x y) z = add x (add y z)) (add_comm : ∀ x y, add x y = add y x)
    (add_le_add : ∀ x y z, le x y → le (add x z) (add y z))
    (add_le_add : ∀ x y z, le x y → le (add x z) (add y z))
    (add_zero : ∀ x, add x zero = x) (add_neg : ∀ x, add x (neg x) = zero)
    (add_zero : ∀ x, add x zero = x) (add_neg : ∀ x, add x (neg x) = zero)
    (by rw [a_one, b_one, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero])
    (Classical.em (x = zero)).elim (fun h => ⟨zero, fun h' => (h' h).elim, fun _ => rfl⟩)
    (cos_add : ∀ x y, cos (add x y) = add (mul (cos x) (cos y)) (neg (mul (sin x) (sin y))))
    (cos_add : ∀ x y, cos (add x y) = add (mul (cos x) (cos y)) (neg (mul (sin x) (sin y))))
    (exp cos sin : R → R) (lg : ℕ → R)
    (exp_add : ∀ x y, exp (add x y) = mul (exp x) (exp y)) (exp_lower : ∀ x, le (add one x) (exp x))
    (exp_add : ∀ x y, exp (add x y) = mul (exp x) (exp y)) (exp_lower : ∀ x, le (add one x) (exp x))
    (exp_lg : ∀ k, exp (lg k) = whole (Nat.succ k))
    (exp_lg : ∀ k, exp (lg k) = whole (Nat.succ k)) (k : ℕ) : φ (lg k) = Real.log (k + 1) := by
    (f' := fun y : ℝ => -s * (y : ℂ) ^ (-s - 1)) (a := a) (b := a + 1) (C := ‖s‖ * a ^ (-s.re - 1))
    (F_mul : ∀ m n, F (m * n) = F m * F n) (F_per : ∀ n, F (n + N) = F n)
    (F_off : ∀ n, ¬ Nat.Coprime n N → F n = 0) :
    (fun _ _ => mem_univ _) (fun j _ => mem_range.mpr (ZMod.val_lt j))
    (fun _ hk => ZMod.val_natCast_of_lt (mem_range.mp hk))
    (fun a => by
    (fun a b => (congrArg φ ((congrArg exp (I.inv_add a b)).trans (exp_add _ _))).trans (I.map_mul _ _))
    (fun j _ => ZMod.natCast_zmod_val j) (fun _ _ => rfl)
    (fun m n => by rw [a_mul, b_mul, mul_parts])
    (fun n => (series_term_differentiable a n).differentiableOn) (series_open δ R)
    (fun n => by rw [a_per, b_per])
    (fun n => ∑ k ∈ range n, Φ ((k + 1 : ℕ) : ZMod N)) (series_periodic Φ hΦ)
    (fun n _ hw => series_term_bound hC hδ n (le_of_lt hw.1)
    (fun n hn => by rw [(off n hn).1, (off n hn).2, Complex.ofReal_zero, zero_mul, add_zero])
    (fun x hx => (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' hs0).hasDerivWithinAt)
    (fun x hx => series_deriv_bound hs ha hx.1) (a + 1)
    (h : ℝ) (h1 : -(1 / 2) ≤ h) (h2 : h ≤ 1 / 2) : e h ≤ 1 + h + 2 * (h * h) := by
    (h : ∀ e : ℝ, 0 < e → ∃ M, ∀ n, -e ≤ A (M + n) ∧ A (M + n) ≤ e) : Tendsto A atTop (𝓝 0) := by
    (h0 : sign Nat.zero = one) (hs : ∀ k, sign (Nat.succ k) = mul (neg one) (sign k))
    (h1 : ∀ x y z : K, x ≤ y → x + z ≤ y + z) (h2 : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x * y)
    (h1 : ∀ x y z : K, x ≤ y → x + z ≤ y + z) (h2 : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x * y) :
    (hA : Tendsto (fun M : ℕ => ∑ k ∈ range M,
    (hA : Tendsto (fun M : ℕ => ∑ k ∈ range M, A k) atTop (𝓝 0))
    (hA : Tendsto (fun M : ℕ => ∑ k ∈ range M, Real.exp (-(σ * Real.log (k + 1))) *
    (hB : Tendsto (fun M : ℕ => ∑ k ∈ range M,
    (hB : Tendsto (fun M : ℕ => ∑ k ∈ range M, B k) atTop (𝓝 0)) : L = 0 := by
    (hB : Tendsto (fun M : ℕ => ∑ k ∈ range M, Real.exp (-(σ * Real.log (k + 1))) *
    (hb : ∀ h : ℝ, |h| ≤ 1 / 2 → |f h - f 0 - h * a| ≤ 2 * (h * h)) : HasDerivAt f a 0 := by
    (he : ∀ x, φ (exp x) = Real.exp (φ x))
    (he : ∀ x, φ (exp x) = Real.exp (φ x))
    (hf : Tendsto (fun M : ℕ => ∑ k ∈ range M, f k) atTop (𝓝 L))
    (hl : ∀ e, ¬ le e zero → ∃ M, ∀ n, le (neg e) (A (plus M n)) ∧ le (A (plus M n)) e) :
    (hl : ∀ k, φ (lg k) = Real.log (k + 1)) :
    (hl : ∀ k, φ (lg k) = Real.log (k + 1)) :
    (hle _ _).2 (le_trans hx (lt_of_lt_of_eq h (hq q).symm).le)
    (hnear.mono fun w hw => tendsto_nhds_unique (series_tendsto_tsum hC (zero_lt_one.trans hw))
    (hp : ∀ m n, plus m n = m + n) (hm : ∀ m n, times m n = m * n) {exp cos sin : R → R} {lg : ℕ → R}
    (hp : ∀ m n, plus m n = m + n) {A g : ℕ → R} {f : ℕ → ℝ} (h0 : A Nat.zero = zero)
    (hp : ∀ m n, plus m n = m + n) {exp cos sin : R → R} {lg : ℕ → R}
    (hs : 0 < s.re) :
    (hs : ∀ k, A (Nat.succ k) = add (A k) (g k)) (hg : ∀ k, φ (g k) = f k)
    (ht : ∀ x, φ (cos x) = Real.cos (φ x) ∧ φ (sin x) = Real.sin (φ x))
    (ht : ∀ x, φ (cos x) = Real.cos (φ x) ∧ φ (sin x) = Real.sin (φ x))
    (hw : ∀ n, φ (whole n) = (n : ℝ)) (he : ∀ x, φ (exp x) = Real.exp (φ x))
    (inv : ∀ x, ¬ x = zero → ∃ y, mul x y = one) :
    (isConnected_compl_singleton_of_one_lt_rank
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz1
    (k : ℕ) : φ (sign k) = (-1 : ℝ) ^ k := by
    (le_antisymm : ∀ x y, le x y → le y x → x = y) (le_total : ∀ x y, le x y ∨ le y x)
    (le_antisymm : ∀ x y, le x y → le y x → x = y) (le_total : ∀ x y, le x y ∨ le y x)
    (le_antisymm : ∀ x y, le x y → le y x → x = y) (le_total : ∀ x y, le x y ∨ le y x) :
    (le_refl : ∀ x, le x x) (le_trans : ∀ x y z, le x y → le y z → le x z)
    (le_refl : ∀ x, le x x) (le_trans : ∀ x y z, le x y → le y z → le x z)
    (le_refl : ∀ x, le x x) (le_trans : ∀ x y z, le x y → le y z → le x z)
    (lub : ∀ S : K → Prop, (∃ x, S x) → (∃ c, ∀ x, S x → x ≤ c) →
    (lub : ∀ S : K → Prop, (∃ x, S x) → (∃ c, ∀ x, S x → x ≤ c) →
    (lub : ∀ S : K → Prop, (∃ x, S x) → (∃ c, ∀ x, S x → x ≤ c) →
    (lub : ∀ S : R → Prop, (∃ x, S x) → (∃ c, ∀ x, S x → le x c) →
    (lub : ∀ S : R → Prop, (∃ x, S x) → (∃ c, ∀ x, S x → le x c) →
    (mem_range.mpr (Nat.mod_lt n hN))
    (mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)) (mul_comm : ∀ x y, mul x y = mul y x)
    (mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)) (mul_comm : ∀ x y, mul x y = mul y x)
    (mul_nonneg : ∀ x y, le zero x → le zero y → le zero (mul x y))
    (mul_nonneg : ∀ x y, le zero x → le zero y → le zero (mul x y))
    (mul_one : ∀ x, mul x one = x) (mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z))
    (mul_one : ∀ x, mul x one = x) (mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z))
    (n : ℕ) : φ (whole n) = (n : ℝ) := by
    (n : ℕ) {w : ℂ} (h1 : δ ≤ w.re) (h2 : ‖w‖ ≤ R) :
    (nonprincipal : ∃ n, Nat.Coprime n N ∧ ¬ (a n = 1 ∧ b n = 0))
    (off : ∀ n, ¬ Nat.Coprime n N → a n = 0 ∧ b n = 0)
    (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    (plus times : ℕ → ℕ → ℕ)
    (plus_succ : ∀ m n, plus m (Nat.succ n) = Nat.succ (plus m n)) (m n : ℕ) : plus m n = m + n := by
    (plus_zero : ∀ m, plus m Nat.zero = m) (plus_succ : ∀ m n, plus m (Nat.succ n) = Nat.succ (plus m n))
    (pythagoras : ∀ x, add (mul (sin x) (sin x)) (mul (cos x) (cos x)) = one)
    (pythagoras : ∀ x, add (mul (sin x) (sin x)) (mul (cos x) (cos x)) = one)
    (R : Type u) (zero one : R) (add mul : R → R → R) (neg : R → R) (le : R → R → Prop)
    (R : ℝ) :
    (Set.right_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one))
    (sin_add : ∀ x y, sin (add x y) = add (mul (sin x) (cos y)) (mul (cos x) (sin y)))
    (sin_add : ∀ x y, sin (add x y) = add (mul (sin x) (cos y)) (mul (cos x) (sin y)))
    (sin_near : ∀ x m, le (neg m) x → le x m → le (add m m) one →
    (sin_near : ∀ x m, le (neg m) x → le x m → le (add m m) one →
    (T : Trig (fun y => φ (cos (ψ y))) (fun y => φ (sin (ψ y)))) (x : R) :
    (tendsto_add_atTop_iff_nat 1).mpr h1
    (tendsto_of_tail _ fun e he => ?_)
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
    (times_succ : ∀ m n, times m (Nat.succ n) = plus (times m n) m) (m n : ℕ) : times m n = m * n := by
    (times_zero : ∀ m, times m Nat.zero = Nat.zero)
    (times_zero : ∀ m, times m Nat.zero = Nat.zero) (times_succ : ∀ m n, times m (Nat.succ n) = plus (times m n) m)
    (whole : ℕ → R) (whole_zero : whole Nat.zero = zero) (whole_succ : ∀ n, whole (Nat.succ n) = add (whole n) one)
    (whole_zero : whole Nat.zero = zero) (whole_succ : ∀ n, whole (Nat.succ n) = add (whole n) one)
    (x : R) : φ (exp x) = Real.exp (φ x) := by
    (x : ℝ) : e x = Real.exp x := by
    (x : ℝ) : HasDerivAt e (e x) x := by
    (zero_ne_one : ¬ zero = one) (inv : ∀ x, ¬ x = zero → ∃ y, mul x y = one)
    (zero_ne_one : ¬ zero = one) (inv : ∀ x, ¬ x = zero → ∃ y, mul x y = one)
    (ZMod.differentiable_LFunction_of_sum_zero hΦ).differentiableOn.analyticOnNhd (series_open _ _)
    (ZMod.LSeriesSummable_of_one_lt_re Φ hs).LSeriesHasSum
    (σ t : ℝ) (h0 : 0 < σ) (h1 : σ < 1)
    (φ : K → ℝ) (hle : ∀ x y, x ≤ y ↔ φ x ≤ φ y) (hq : ∀ q : ℚ, φ (q : K) = (q : ℝ)) (y : ℝ) :
    (φ : R → ℝ) (ψ : ℝ → R) : Prop where
    (∀ (N : ℕ) (a b : ℕ → R) (σ t : R) (A B : ℕ → R), ¬ N = Nat.zero →
    (∀ (σ t : R) (sign A B : ℕ → R), ¬ le σ zero → ¬ le one σ →
    @iso_of_field R
    A M = ∑ k ∈ range M, f k := by
    add x x = one :=
    AnalyticOnNhd ℂ (fun w : ℂ => ∑' n, series_term a n w) ({w : ℂ | δ < w.re} ∩ Metric.ball 0 R) :=
    c x = Real.cos x ∧ s x = Real.sin x := by
    Complex.neg_re, Complex.one_re]
    Complex.sin_neg, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    const_of_hasDerivAt h1 x
    Differentiable ℂ fun w : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-w) :=
    DifferentiableOn.analyticOnNhd
    DifferentiableOn.analyticOnNhd
    e 0 = 1 := by
    exact ((times_succ m n).trans (hp _ _)).trans h
    exact abs_le.2 ⟨by linarith, by linarith⟩
    exact Finset.sum_congr rfl fun k _ => h k
    exact h
    exact h
    exact h
    exact h
    exact h
    exact h
    exact h
    exact h
    exact h3⟩
    exact hn' ⟨(re_point _ _).symm.trans (congrArg Complex.re e),
    exact not_le.2 he
    exact not_lt.2 ((hle _ _).1 (hm _ (low q h2))) (lt_of_lt_of_eq h1 (hq q).symm)
    exact not_lt.2 ((hle _ _).1 (hm' _ (up q h1))) (lt_of_eq_of_lt (hq q) h2)
    exact term_parts _ _ _ _ _
    F_off _ fun hc => hx (by
    Finset.mem_insert.mpr ((zmod_two x).imp_right Finset.mem_singleton.mpr)
    fun k => ((congrArg φ (hs k)).trans (I.map_add _ _)).trans (congrArg (fun z => φ (A k) + z) (hg k)))
    fun x => φ.injective (hψ (φ x))⟩
    funext fun y => by rw [← T.cos_add, add_sub_cancel]
    funext fun y => by rw [← T.sin_add, add_sub_cancel]
    h2.congr_right (fun h => (sub_zero h).symm)
    h2.ne' (congrArg Complex.re (Set.mem_singleton_iff.mp h))
    HasDerivAt (fun y => f (y - x)) a x :=
    HasDerivAt e 1 0 := by
    have := abs_le.1 hh
    have e : (a n : ℂ) + (b n : ℂ) * Complex.I = 1 := by
    have h : ((n + N + 1 : ℕ) : ZMod N) = ((n + 1 : ℕ) : ZMod N) := by
    have h := (congrArg (fun z => z + m) ih).trans (Nat.mul_succ m n).symm
    have h := (exp_deriv e hadd hlow y).fun_mul (hasDerivAt_neg y).exp
    have h := (hc.fun_mul hc).fun_add (hs.fun_mul hs)
    have h := congrArg φ (cos_add (ψ a) (ψ b))
    have h := congrArg φ (hs k)
    have h := congrArg φ (pythagoras (ψ a))
    have h := congrArg φ (sin_add (ψ a) (ψ b))
    have h := congrArg φ (whole_succ n)
    have h := sin_near (ψ a) (ψ m) ((I.map_le _ _).2 (by rw [I.map_neg, I.right, I.right]; exact h1))
    have h0 : e y * Real.exp (-y) + e y * (Real.exp (-y) * -1) = 0 := by ring
    have h0 : ∀ u v w z : ℝ, (-w - -z) * (u - v) + (u - v) * (-w - -z)
    have h3 := h2 (-1) (-1) (neg_nonneg.2 h) (neg_nonneg.2 h)
    have hc := (T.cos_deriv y).fun_sub (Real.hasDerivAt_cos y)
    have hs := (T.sin_deriv y).fun_sub (Real.hasDerivAt_sin y)
    I.twice (grh_real G N hN (fun n => φ (a n)) (fun n => φ (b n))
    I.twice (rh_real H (φ σ) (φ t) (I.pos h0) (I.lt_one h1)
    intro h
    intro M
    IsStrictOrderedRing K := by
    le_sub_iff_add_le.2 (hm _ ⟨n + 1, by rw [Nat.cast_succ, hn]⟩)
    LinearOrder R where
    lt_of_le_of_ne (h2 a b ha.le hb.le) (mul_ne_zero ha.ne' hb.ne').symm
    mul_comm mul_one mul_add zero_ne_one inv le_refl le_trans le_antisymm le_total add_le_add mul_nonneg lub
    mul_le_mul h2 h3 (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR0
    Nat.cast_two] at h1
    obtain ⟨n, hn, hn'⟩ := nonprincipal
    one_mul, mul_one]
    Real.rpow_le_rpow_of_exponent_le hn (sub_le_sub_right (neg_le_neg h1) 1)
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hs)
    refine zero_of_parts _ _ _ (-Complex.I) _ (fun k => ?_) (tendsto_LFunction alt sum_alt hs0) hA hB
    refine zero_of_parts _ _ _ Complex.I _ (fun k => ?_)
    refine ⟨?_, mem_ball_zero_iff.mpr ?_⟩
    ring
    ring
    ring
    rw [alt_succ, cpow_split]
    rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul]
    rw [Complex.ofReal_re]; linarith
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [h0] at h
    rw [h0] at h
    rw [hn, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_natCast,
    rw [hχ, cpow_split]
    rw [I.map_add, I.map_mul, I.map_mul, I.map_one] at h
    rw [I.map_add, I.map_one, ih, ← Nat.cast_succ] at h
    rw [I.map_le, I.map_le, I.map_neg, I.map_mul, I.map_add, I.map_neg, I.right, I.right] at h
    rw [I.map_le, I.right, I.map_zero]
    rw [I.map_mul, I.map_neg, I.map_one, ih, ← pow_succ'] at h
    rw [Nat.add_right_comm n 1 N, sum_range_succ, sum_range_succ, ih, h]
    rw [neg_mul_neg, mul_one] at h3
    rw [sum_range_succ (fun k => a k * e k), ih,
    rw [ZMod.val_mul, hmod, F_mul]
    rw [← Complex.natCast_log, Nat.cast_succ]
    rw [← I.inv_add, I.map_add, I.map_mul, I.map_mul] at h
    rw [← I.inv_add, I.map_add, I.map_neg, I.map_mul, I.map_mul] at h
    series_sum_range fun j => Φ (j + 1)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    sum_congr rfl fun k _ => congrArg Φ (Nat.cast_succ k)
    Summable fun n : ℕ => C * (R * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1)) := by
    Summable.of_norm_bounded (series_summable_bound C ‖s‖ hs)
    Tendsto (fun M : ℕ => (∑ i ∈ range M, a i) * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    Tendsto (fun M : ℕ => ∑ k ∈ range M, a k * ((k + 1 : ℕ) : ℂ) ^ (-s)) atTop
    Tendsto (fun M : ℕ => ∑ k ∈ range M, f k) atTop (𝓝 0) := by
    Tendsto (fun M : ℕ => ∑ k ∈ range M, Φ ((k + 1 : ℕ) : ZMod N) * ((k + 1 : ℕ) : ℂ) ^ (-s)) atTop
    Tendsto (fun M : ℕ => ∑ k ∈ range M, Φ ((k + 1 : ℕ) : ZMod N) * ((k + 1 : ℕ) : ℂ) ^ (-s)) atTop
    tendsto_nhds_unique (hf.congr e) (hA'.add (hB'.mul_const c))
    Trig (fun y => φ (cos (ψ y))) (fun y => φ (sin (ψ y))) where
    ZMod.LFunction (fun _ : ZMod N => (1 : ℂ)) s = riemannZeta s := by
    ZMod.LFunction alt s = (1 - 2 * ((2 : ℕ) : ℂ) ^ (-s)) * riemannZeta s := by
    |s x - x| ≤ x * x := by
    |s x| ≤ |x + x| := by
    · rw [Complex.norm_of_nonneg (by linarith)]; linarith
    · show s.re / 2 < ((‖s‖ + 2 : ℝ) : ℂ).re
    σ + σ = 1 := by
    σ + σ = 1 := by
    φ (cos x) = Real.cos (φ x) ∧ φ (sin x) = Real.sin (φ x) := by
    ψ (x + y) = add (ψ x) (ψ y) :=
    ψ.LFunction z = 0 → 0 < z.re ∧ z.re < 1 → z.re = 1 / 2
    ‖((a + 1 : ℝ) : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 1 + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
    ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    ‖g n‖ ≤ ∑ k ∈ range N, ‖g k‖ := by
    ‖series_term a n w‖ ≤ C * (R * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1)) := by
    ∀ (N : ℕ) (a b : ℕ → R) (σ t : R) (A B : ℕ → R), ¬ N = Nat.zero →
    ∀ (σ t : R) (sign A B : ℕ → R), ¬ le σ zero → ¬ le one σ →
    ∃ i : R → R, ∀ x, (¬ x = zero → mul x (i x) = one) ∧ (x = zero → i x = zero) :=
    ∃ x y, n = times (Nat.gcd n N) x ∧ N = times (Nat.gcd n N) y :=
    ∃ x, φ x = y := by
    ∃ φ : K →+* ℝ, ∀ x y, x ≤ y ↔ φ x ≤ φ y :=
    ∃ φ ψ, IsIso (0 : K) 1 (fun x y => x + y) (fun x y => x * y) (fun x => -x) (fun x y => x ≤ y) φ ψ := by
    ∃ φ ψ, IsIso zero one add mul neg le φ ψ :=
    ∃ χ : DirichletCharacter ℂ N, ∀ n : ℕ, χ (n : ZMod N) = F n := by
    ∑ k ∈ range (n + N), Φ ((k + 1 : ℕ) : ZMod N) = ∑ k ∈ range n, Φ ((k + 1 : ℕ) : ZMod N) := by
    ∑ k ∈ range M, a k * e k =
    ∑ k ∈ range N, Φ ((k + 1 : ℕ) : ZMod N) = 0 := by
    ∑ k ∈ range N, Ψ (k : ZMod N) = ∑ j, Ψ j :=
    ⟨half_lt_self hs, mem_ball_zero_iff.mpr (by linarith)⟩
    ⟨x, fun y hy => hy.elim fun n hn => not_lt.1 fun hlt => h ⟨n, lt_of_lt_of_eq hlt hn.symm⟩⟩
    ⟨x, y, hx.trans (hm _ _).symm, hy.trans (hm _ _).symm⟩
  ((series_cpow_differentiable n).sub (series_cpow_differentiable (n + 1))).const_mul _
  (Complex.differentiableOn_tsum_of_summable_norm (series_summable_bound C R hδ)
  (exists_inv zero one mul inv).elim fun i hi =>
  (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  (Nat.gcd_dvd_left n N).elim fun x hx => (Nat.gcd_dvd_right n N).elim fun y hy =>
  (∑ i ∈ range (n + 1), a i) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 1 + 1 : ℕ) : ℂ) ^ (-s))
  Classical.axiomOfChoice (r := fun x y => (¬ x = zero → mul x y = one) ∧ (x = zero → y = zero)) fun x =>
  cos_add : ∀ x y, c (x + y) = c x * c y + -(s x * s y)
  cos_add a b := by
  exact (((summable_nat_add_iff 1).mpr h).mul_left R).mul_left C
  exact (mul_inv_eq_one₀ (Real.exp_ne_zero x)).1 h2
  exact (mul_left_cancel₀ h3 ((mul_one _).trans h1)).symm
  exact (ZMod.LFunction_eq_LSeries _ hz).trans (LSeries_one_eq_riemannZeta hz)
  exact abs_le.2 h
  exact abs_le.2 ⟨by linarith, by linarith⟩
  exact abs_nonpos_iff.1 h
  exact double_of_half (hr.symm.trans (H _ hz (not_trivial_zero hs0) hne))
  exact double_of_half (hr.symm.trans (H N χ _ hL ⟨hs0, hs1⟩))
  exact h
  exact h
  exact h
  exact h
  exact h
  exact h1
  exact h1
  exact h1
  exact h1.trans (h2.trans (h3.trans hΦ))
  exact h1.trans h2
  exact h2.congr fun M => (series_by_parts a (fun k => ((k + 1 : ℕ) : ℂ) ^ (-s)) M).symm
  exact h3.ne h1
  exact hb h hh.le
  exact IsStrictOrderedRing.of_mul_pos fun a b ha hb =>
  exact le_of_mul_le_mul_right (le_trans a3 (le_trans (le_add_of_nonneg_right a4) a5.ge)) a6
  exact lt_asymm hs (mul_neg_of_neg_of_pos (neg_lt_zero.mpr two_pos) (Nat.cast_add_one_pos n))
  exact lt_of_le_of_lt (abs_le.2 (hM d)) (half_lt_self he)
  exact mul_le_mul (hC (n + 1)) ((series_step (hδ.trans_le h1) n).trans h4) (norm_nonneg _) hC0
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx (by linarith)) (norm_nonneg s)
  exact mul_le_mul_of_nonneg_right (hC M) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact not_lt.2 h1 (sub_one_lt m)
  exact series_tendsto_tsum hC hs
  exact single_le_sum (f := fun k => ‖g k‖) (fun k _ => norm_nonneg (g k))
  exact ⟨I.rh H hp he ht hl, I.grh G hp hm he ht hl⟩
  exact ⟨sub_eq_zero.1 h3.1, sub_eq_zero.1 h3.2⟩
  exact ⟨φ, ψ, φ.map_zero, φ.map_one, φ.map_add, φ.map_mul, φ.map_neg, hle, hψ,
  exact ⟨⟨⟨⟨fun x => F x.val, hone⟩, hmul⟩, hoff⟩, hcast⟩
  fun _ => DifferentiableAt.const_cpow differentiableAt_id.neg
  fun N a b σ t _ _ hN a1 b1 am bm ap bp off np h0 h1 A0 As B0 Bs Al Bl =>
  fun σ t _ _ _ h0 h1 s0 ss A0 As B0 Bs Al Bl =>
  HasDerivAt.comp_sub_const x x (by rw [sub_self]; exact hd)
  have : IsOrderedAddMonoid K := { add_le_add_left := fun a b h c => h1 a b c h }
  have : NeZero N := ⟨hN⟩
  have : ZeroLEOneClass K := ⟨(le_total (0 : K) 1).elim id fun h => by
  have := arch_of lub
  have := strict_of h1 h2
  have a1 : e h * e (-h) = 1 := by rw [← hadd, add_neg_cancel, exp_zero' e hadd hlow]
  have a2 : 0 ≤ e h := le_trans (by linarith) (hlow h)
  have a3 : e h * (1 + -h) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (hlow (-h)) a2) a1.le
  have a4 : 0 ≤ (h * h) * (1 - 2 * h) := mul_nonneg (mul_self_nonneg h) (by linarith)
  have a5 : (1 + h + 2 * (h * h)) * (1 + -h) = 1 + (h * h) * (1 - 2 * h) := by ring
  have a6 : 0 < 1 + -h := by linarith
  have b1 := exp_upper e hadd hlow h (abs_le.1 hh).1 (abs_le.1 hh).2
  have b2 := hlow h
  have b3 : 0 ≤ e h - 1 - h := by linarith
  have e : ((x.val : ℕ) : ZMod 2) = x := ZMod.natCast_zmod_val x
  have e : ({0, 1} : Finset (ZMod 2)) = Finset.univ := Finset.eq_univ_of_forall fun x =>
  have e : s = ((-2 * (n + 1) : ℝ) : ℂ) := by
  have e : ∀ M : ℕ, ∑ k ∈ range M, f k =
  have h : g (n % N) = g n := Function.Periodic.map_mod_nat hg n
  have h : Summable fun n : ℕ => (n : ℝ) ^ (-δ - 1) := Real.summable_nat_rpow.mpr (by linarith)
  have h : φ (cos (ψ (φ x))) = Real.cos (φ x) ∧ φ (sin (ψ (φ x))) = Real.sin (φ x) := T.eq_cos_sin (φ x)
  have h : φ (exp (ψ (φ x))) = Real.exp (φ x) := eq_exp (fun y => φ (exp (ψ y)))
  have h := alt_succ 0
  have h := congrArg φ (exp_lg k)
  have h := hM n
  have h := LFunction_const (N := 2) hs
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun y : ℝ => (y : ℂ) ^ (-s))
  have h := series_step_real hs (a := ((n + 1 : ℕ) : ℝ)) (Nat.cast_pos.mpr (Nat.succ_pos n))
  have h := T.near x |x| (neg_abs_le x) (le_abs_self x) (by linarith)
  have h := T.near_abs 0 (by rw [abs_zero]; exact one_half_pos.le)
  have h0 : |h / 2| ≤ 1 / 2 := by
  have h1 : HasSum (LSeries.term (fun n : ℕ => Φ (n : ZMod N)) s)
  have h1 : m ≤ m - 1 := hm' _ fun y hy => hy.elim fun n hn =>
  have h1 : Summable fun n => series_term a n s :=
  have h1 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
  have h1 : ¬ le (ψ e) zero := by
  have h1 : ∀ y, HasDerivAt (fun y => (c y - Real.cos y) * (c y - Real.cos y)
  have h1 : ∀ y, HasDerivAt (fun y => e y * Real.exp (-y)) 0 y := fun y => by
  have h1 : ∑ k ∈ range N, Φ ((k + 1 : ℕ) : ZMod N) = ∑ k ∈ range N, Φ ((k : ZMod N) + 1) :=
  have h1 := ((hasDerivAt_shift T.cos_deriv_zero x).const_mul (c x)).fun_add
  have h1 := ((hasDerivAt_shift T.cos_deriv_zero x).const_mul (s x)).fun_add
  have h1 := (hasDerivAt_shift (exp_deriv_zero e hadd hlow) x).const_mul (e x)
  have h1 := abs_le_iff_mul_self_le.1 (T.abs_sin_le (h / 2) h0)
  have h1 := congrArg norm (sub_eq_zero.mp h)
  have h1 := hadd 0 0
  have h1 := T.cos_add 0 0
  have h1 := T.near_abs h hh
  have h1 := T.near_abs x hx
  have h2 : (1 : ℝ) < (((2 : ℝ) : ℝ) : ℂ).re := one_lt_two
  have h2 : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ (-s.re) :=
  have h2 : (c x - Real.cos x) * (c x - Real.cos x) + (s x - Real.sin x) * (s x - Real.sin x)
  have h2 : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h : ℝ => h := Asymptotics.isLittleO_pow_id Nat.one_lt_two
  have h2 : (fun y => c x * c (y - x) + -(s x * s (y - x))) = c :=
  have h2 : (fun y => e x * e (y - x)) = e := funext fun y => by rw [← hadd, add_sub_cancel]
  have h2 : (fun y => s x * c (y - x) + c x * s (y - x)) = s :=
  have h2 : e x * Real.exp (-x) = e 0 * Real.exp (-0) := const_of_hasDerivAt h1 x
  have h2 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
  have h2 : |s x| - |x| ≤ |s x - x| := abs_sub_abs_le_abs_sub _ _
  have h2 : ∑ k ∈ range N, Φ ((k : ZMod N) + 1) = ∑ j : ZMod N, Φ (j + 1) :=
  have h2 := (tendsto_add_atTop_iff_nat 1).mpr h1.tendsto_sum_nat
  have h2 := h1.hasSum.tendsto_sum_nat.add (series_tail hC hs)
  have h2 := hlow 0
  have h2 := mul_self_nonneg h
  have h2 := T.cos_add (h / 2) (h / 2)
  have h2 := T.pyth 0
  have h3 : ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-δ - 1) :=
  have h3 : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h : ℝ => h - 0 :=
  have h3 : e 0 ≠ 0 := (lt_of_lt_of_le one_pos h2).ne'
  have h3 : |x| * |x| ≤ |x| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)
  have h3 : ∑ j : ZMod N, Φ (j + 1) = ∑ j, Φ j := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) Φ
  have h3 := h2.const_mul C
  have h3 := mul_lt_mul_of_pos_left h2 (two_pos : (0 : ℝ) < 2)
  have h3 := mul_self_add_mul_self_eq_zero.1 h2
  have h3 := T.pyth (h / 2)
  have h4 : ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) ≤ R * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1) :=
  have h4 := mul_self_nonneg (s (h / 2))
  have hA' := (Complex.continuous_ofReal.tendsto 0).comp hA
  have hB' := (Complex.continuous_ofReal.tendsto 0).comp hB
  have hC := series_bound_of_periodic (NeZero.pos N)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hcast : ∀ n : ℕ, F (n : ZMod N).val = F n := fun n => by rw [ZMod.val_natCast, hmod]
  have he : ((Real.log (k + 1) : ℝ) : ℂ) * (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
  have he := I.map_exp exp_add exp_lower
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hL hU hz
  have hf : AnalyticOnNhd ℂ (ZMod.LFunction (fun _ : ZMod N => (1 : ℂ))) ({1}ᶜ : Set ℂ) :=
  have hF := series_analytic hC hδ (‖s‖ + 3)
  have hg : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hL : AnalyticOnNhd ℂ (ZMod.LFunction Φ)
  have hl : Complex.log ((k + 1 : ℕ) : ℂ) = ((Real.log (k + 1) : ℝ) : ℂ) := by
  have hL : L = ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * c :=
  have hL : ZMod.LFunction alt ((σ : ℂ) + (t : ℂ) * Complex.I) = 0 := by
  have hL : ZMod.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I) = 0 := by
  have hl := map_lg (I.map_whole whole_zero whole_succ) he exp_lg
  have hm := times_eq hp times_zero times_succ
  have hmod : ∀ n, F (n % N) = F n := Function.Periodic.map_mod_nat F_per
  have hmul : ∀ x y : ZMod N, F (x * y).val = F x.val * F y.val := fun x y => by
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hne : (((2 : ℝ) : ℝ) : ℂ) ∈ ({1}ᶜ : Set ℂ) := fun h =>
  have hne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => hs1.ne (congrArg Complex.re h)
  have hne : χ ≠ 1 := by
  have hnear : ∀ᶠ w in 𝓝 ((‖s‖ + 2 : ℝ) : ℂ), 1 < w.re :=
  have hoff : ∀ x : ZMod N, ¬ IsUnit x → F x.val = 0 := fun x hx =>
  have hone : F (1 : ZMod N).val = 1 := by rw [← Nat.cast_one (R := ZMod N), hcast, F_one]
  have hp : (0 : ℝ) < 1 / 2 := one_half_pos
  have hp := plus_eq plus_zero plus_succ
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
  have hr := re_point σ t
  have hr := re_point σ t
  have hR0 : 0 ≤ R := (norm_nonneg _).trans h2
  have hre : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs)
  have hs0 : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := lt_of_lt_of_eq h0 hr.symm
  have hs0 : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := lt_of_lt_of_eq h0 hr.symm
  have hs1 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 1 := lt_of_eq_of_lt hr h1
  have hs1 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 1 := lt_of_eq_of_lt hr h1
  have hsU : s ∈ {w : ℂ | s.re / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 3) :=
  have ht := I.map_trig (I.trig sin_add cos_add pythagoras sin_near)
  have hU : IsPreconnected ({w : ℂ | s.re / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 3)) :=
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (((2 : ℝ) : ℝ) : ℂ) :=
  have hz : ((‖s‖ + 2 : ℝ) : ℂ) ∈ {w : ℂ | s.re / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 3) := by
  have hz := (mul_eq_zero.mp hL).resolve_left (factor_ne_zero hs1)
  have hz1 : 1 < ((‖s‖ + 2 : ℝ) : ℂ).re := by
  have hδ : 0 < s.re / 2 := half_pos hs
  have low : ∀ q : ℚ, (q : ℝ) < y → φ (q : K) ≤ y := fun q h => (lt_of_eq_of_lt (hq q) h).le
  have up : ∀ q : ℚ, y < (q : ℝ) → ∀ x, φ x ≤ y → x ≤ (q : K) := fun q h x hx =>
  I.inj (((I.map_add x x).trans h).trans I.map_one.symm)
  I.inj (by rw [I.map_add, I.right, I.right, I.right])
  induction k with
  induction M with
  induction M with
  induction n with
  induction n with
  induction n with
  induction n with
  intro h
  intro z hz
  is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv) x 0
  le := le
  le_antisymm := le_antisymm
  le_refl := le_refl
  le_total := le_total
  le_trans := le_trans
  left : ∀ x, ψ (φ x) = x
  linarith
  linarith
  linarith
  linear_combination (-((e : ℂ) * (y : ℂ) * (s : ℂ))) * Complex.I_mul_I
  linear_combination (-((y : ℂ) * (w : ℂ))) * Complex.I_mul_I
  linear_combination h
  map_add : ∀ x y, φ (add x y) = φ x + φ y
  map_le : ∀ x y, le x y ↔ φ x ≤ φ y
  map_mul : ∀ x y, φ (mul x y) = φ x * φ y
  map_neg : ∀ x, φ (neg x) = -φ x
  map_one : φ one = 1
  map_zero : φ zero = 0
  near : ∀ x m, -m ≤ x → x ≤ m → m + m ≤ 1 → -(m * m) ≤ s x + -x ∧ s x + -x ≤ m * m
  near a m h1 h2 h3 := by
  not_le.1 fun h' => h ((I.map_le _ _).2 (le_of_eq_of_le I.map_one h'))
  not_le.1 fun h' => h ((I.map_le _ _).2 (le_of_le_of_eq h' I.map_zero.symm))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨m, hm, hm'⟩ := lub (fun x => φ x ≤ y)
  obtain ⟨m, hm, hm'⟩ := lub (fun y => ∃ n : ℕ, (n : K) = y) ⟨_, 0, rfl⟩
  obtain ⟨M, hM⟩ := h (e / 2) (half_pos he)
  obtain ⟨M, hM⟩ := hl (ψ e) h1
  obtain ⟨φ, hle⟩ := hom_of K
  obtain ⟨φ, ψ, I⟩ := iso_of_bare R zero one add mul neg le add_assoc add_comm add_zero add_neg mul_assoc
  obtain ⟨χ, hχ⟩ := exists_character N (fun n => (a n : ℂ) + (b n : ℂ) * Complex.I)
  obtain ⟨ψ, hψ⟩ := Classical.axiomOfChoice (surj_of lub φ hle (map_ratCast φ))
  pyth : ∀ x, s x * s x + c x * c x = 1
  pyth a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ (ZMod.val_lt x)) with h | h
  refine (Metric.eventually_nhds_iff.2 ⟨1 / 2, hp, fun h hh => ?_⟩)
  refine archimedean_iff_nat_lt.2 (fun x => Classical.byContradiction fun h => ?_)
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 2 ?_) h3
  refine h2.congr fun M => ?_
  refine HasDerivAt.of_isLittleO ?_
  refine hasDerivAt_of_sq c 0 (fun h hh => ?_)
  refine hasDerivAt_of_sq e 1 (fun h hh => ?_)
  refine hasDerivAt_of_sq s 1 (fun h hh => ?_)
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hpc hne (Filter.mem_of_superset hV ?_) hs
  refine Metric.tendsto_atTop.2 (fun e he => ?_)
  refine squeeze_zero_norm (fun M => ?_) h3
  refine sum_congr rfl fun k _ => ?_
  refine Tendsto.congr (eq_sum_of_rec (fun n => φ (A n)) f ((congrArg φ h0).trans I.map_zero)
  refine ⟨M, fun n => ?_⟩
  refine ⟨M, fun n hn => ?_⟩
  refine ⟨m, le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)⟩
  right : ∀ y, φ (ψ y) = y
  rintro ⟨n, hn⟩
  rw [abs_mul_abs_self, mul_one] at h3
  rw [abs_mul_abs_self, ← sub_eq_add_neg] at h
  rw [add_halves] at h1 h2
  rw [add_sub_cancel_left, mul_one] at h
  rw [add_zero, neg_zero, add_zero] at h1
  rw [add_zero] at h1 h2
  rw [add_zero] at h2
  rw [alt, ZMod.val_natCast, pow_succ, ← neg_one_pow_eq_pow_mod_two, pow_succ, mul_assoc, neg_mul_neg,
  rw [alt, ZMod.val_zero, zero_add, pow_one]
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  rw [Complex.cpow_def_of_ne_zero hk, hl, he, Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg,
  rw [e, Complex.ofReal_re] at hs
  rw [exp_zero' e hadd hlow, mul_one, abs_of_nonneg b3]
  rw [exp_zero' e hadd hlow, neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at h2
  rw [h, add_halves]
  rw [h2, mul_one] at h1
  rw [h2, mul_zero, mul_one, zero_add] at h1
  rw [h2, mul_zero, mul_one, zero_add] at h1
  rw [he, hw, Nat.cast_succ] at h
  rw [hL, Complex.ofReal_zero, zero_mul, add_zero]
  rw [I.left] at h
  rw [I.left] at h
  rw [I.map_le, I.map_le, I.map_neg, I.right, hp] at h
  rw [LFunction_alt hne] at hL
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), Complex.cpow_neg, div_eq_mul_inv]
  rw [mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)] at h3
  rw [mul_zero] at h3
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos M), Complex.neg_re]
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx), Complex.sub_re,
  rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos two_pos, Complex.norm_two, Complex.neg_re,
  rw [norm_sub_rev]
  rw [Real.dist_eq, sub_zero, hd]
  rw [Real.dist_eq, sub_zero] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, smul_eq_mul, abs_of_nonneg (sq_nonneg h), pow_two]
  rw [Real.rpow_neg_one] at h2
  rw [series_term, norm_mul]
  rw [sub_zero, mul_zero] at h
  rw [sum_range_succ', LSeries.term_zero, add_zero]
  rw [sum_zmod_two, alt_zero, alt_one, neg_add_cancel]
  rw [T.cos_zero, mul_zero, sub_zero]
  rw [T.cos_zero, T.sin_zero, Real.cos_zero, Real.sin_zero, sub_self, sub_self, mul_zero, add_zero] at h2
  rw [T.sin_zero, mul_zero] at h1 h2
  rw [T.sin_zero, sub_zero, mul_one]
  rw [zero_add] at h2
  rw [ZMod.LFunction, sum_zmod_two, map_zero, HurwitzZeta.hurwitzZeta_zero, alt_zero, alt_one]
  rw [ZMod.LFunction, sum_zmod_two, map_zero, HurwitzZeta.hurwitzZeta_zero] at h
  rw [ZMod.LFunction_eq_LSeries Φ hs]
  rw [← e, Finset.sum_pair zero_ne_one]
  rw [← h, Real.log_exp]
  rw [← h]
  rw [← heq]
  rw [← I.left x, h, I.left]
  rw [← Nat.cast_succ (n + 1), Complex.ofReal_natCast, Complex.ofReal_natCast] at h
  rw [← two_mul, abs_mul, abs_two]
  rwa [zero_add, Nat.cast_one, pow_zero] at h
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
  sin_add : ∀ x y, s (x + y) = s x * c y + c x * s y
  sin_add a b := by
  sum_nbij' (fun k : ℕ => (k : ZMod N)) (fun j : ZMod N => j.val)
  toDecidableLE := Classical.decRel _
  {φ : R → ℝ} {ψ : ℝ → R}
  | succ k ih =>
  | succ M ih =>
  | succ M ih => rw [hs, ih, sum_range_succ]
  | succ n ih =>
  | succ n ih =>
  | succ n ih =>
  | succ n ih => exact (plus_succ m n).trans (congrArg Nat.succ ih)
  | zero => exact ((congrArg φ h0).trans I.map_one).trans (pow_zero _).symm
  | zero => exact ((congrArg φ whole_zero).trans I.map_zero).trans Nat.cast_zero.symm
  | zero => exact (times_zero m).trans (Nat.mul_zero m).symm
  | zero => exact plus_zero m
  | zero => rw [h0, sum_range_zero]
  | zero => rw [Nat.zero_add, series_period_zero Φ hΦ, sum_range_zero]
  | zero => rw [sum_range_zero, sum_range_zero, sum_range_zero, zero_mul, add_zero]
  · exact Or.inl (by rw [← e, h, Nat.cast_zero])
  · exact Or.inr (by rw [← e, h, Nat.cast_one])
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (z : ℂ),
  ⟨(ConditionallyCompleteLinearOrderedField.inducedOrderRingHom K ℝ).toRingHom, fun _ _ =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ### A complete ordered field is the reals -/
/-! ### Carrying everything along the isomorphism -/
/-! ### Dirichlet L-functions -/
/-! ### Facts about the reals alone -/
/-! ### Shared steps -/
/-! ### The zeta function -/
/-! From the Riemann Hypothesis and its generalization to Dirichlet L-functions, in Mathlib's terms,
/-- A bare total order as a linear order. -/
/-- A complex series made of two real series that tend to zero has the limit zero. -/
/-- A multiplicative periodic function that vanishes off the units is a Dirichlet character. -/
/-- A periodic function of mean zero: its Dirichlet series converges to its L-function right of 0. -/
/-- A periodic sequence is bounded. -/
/-- A power of a positive whole number, in real terms. -/
/-- A sum over the first N naturals is the sum over all residues. -/
/-- Both hypotheses in any complete ordered field, with nothing of Mathlib in the conclusion. -/
/-- Inverse maps between a bare ordered field and the reals that keep the operations. -/
/-- Right of 1 the series converges to the L-function. -/
/-- Summation by parts. -/
/-- The difference of two consecutive powers. -/
/-- The hypothesis for Dirichlet L-functions in Mathlib's terms: a zero in the critical strip lies on the line. -/
/-- The L-function of the constant 1 is the zeta function. -/
/-- The laws of a cosine and a sine on the reals. -/
/-- The signs of the alternating series. -/
/-- The terms of the series after summation by parts. -/
/-- With bounded partial sums, the Dirichlet series converges right of 0. -/
@[reducible] noncomputable def linOrd {R : Type u} (le : R → R → Prop)
def MathlibGRH : Prop :=
end Bridge
end carry
end Model
end Real
end Series
import Mathlib
namespace Bridge
noncomputable def alt (j : ZMod 2) : ℂ := (-1) ^ (j.val + 1)
noncomputable def series_term (a : ℕ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
open Filter Topology Finset
section carry
section Model
section Real
section Series
structure IsIso {R : Type u} (zero one : R) (add mul : R → R → R) (neg : R → R) (le : R → R → Prop)
structure Trig (c s : ℝ → ℝ) : Prop where
theorem alt_one : alt 1 = 1 := by
theorem alt_succ (k : ℕ) : alt ((k + 1 : ℕ) : ZMod 2) = (-1) ^ k := by
theorem alt_zero : alt 0 = -1 := by
theorem arch_of {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem const_of_hasDerivAt {g : ℝ → ℝ} (hg : ∀ x, HasDerivAt g 0 x) (x : ℝ) : g x = g 0 :=
theorem cpow_split (σ t : ℝ) (k : ℕ) :
theorem double_of_half {σ : ℝ} (h : σ = 1 / 2) : σ + σ = 1 := by
theorem eq_exp (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
theorem eq_sum_of_rec (A f : ℕ → ℝ) (h0 : A 0 = 0) (hs : ∀ k, A (k + 1) = A k + f k) (M : ℕ) :
theorem exists_character (N : ℕ) [NeZero N] (F : ℕ → ℂ) (F_one : F 1 = 1)
theorem exists_inv {R : Type u} (zero one : R) (mul : R → R → R)
theorem exp_deriv (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
theorem exp_deriv_zero (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x) :
theorem exp_upper (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
theorem exp_zero' (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x) :
theorem factor_ne_zero {s : ℂ} (hs : s.re < 1) : (1 - 2 * ((2 : ℕ) : ℂ) ^ (-s)) ≠ 0 := by
theorem gcd_split {times : ℕ → ℕ → ℕ} (hm : ∀ m n, times m n = m * n) (n N : ℕ) :
theorem grh_real (H : MathlibGRH) (N : ℕ) (hN : N ≠ 0) (a b : ℕ → ℝ)
theorem hasDerivAt_of_sq (f : ℝ → ℝ) (a : ℝ)
theorem hasDerivAt_shift {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0) (x : ℝ) :
theorem hom_of (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] :
theorem im_point (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by
theorem IsIso.grh (I : IsIso zero one add mul neg le φ ψ) (G : MathlibGRH) {plus times : ℕ → ℕ → ℕ}
theorem IsIso.inj (I : IsIso zero one add mul neg le φ ψ) {x y : R} (h : φ x = φ y) : x = y := by
theorem IsIso.inv_add (I : IsIso zero one add mul neg le φ ψ) (x y : ℝ) :
theorem IsIso.lt_one (I : IsIso zero one add mul neg le φ ψ) {x : R} (h : ¬ le one x) : φ x < 1 :=
theorem IsIso.map_exp (I : IsIso zero one add mul neg le φ ψ) {exp : R → R}
theorem IsIso.map_sign (I : IsIso zero one add mul neg le φ ψ) {sign : ℕ → R}
theorem IsIso.map_trig (I : IsIso zero one add mul neg le φ ψ) {cos sin : R → R}
theorem IsIso.map_whole (I : IsIso zero one add mul neg le φ ψ) {whole : ℕ → R}
theorem IsIso.pos (I : IsIso zero one add mul neg le φ ψ) {x : R} (h : ¬ le x zero) : 0 < φ x :=
theorem IsIso.rh (I : IsIso zero one add mul neg le φ ψ) (H : RiemannHypothesis) {plus : ℕ → ℕ → ℕ}
theorem IsIso.tendsto (I : IsIso zero one add mul neg le φ ψ) {plus : ℕ → ℕ → ℕ}
theorem IsIso.trig (I : IsIso zero one add mul neg le φ ψ) {cos sin : R → R}
theorem IsIso.twice (I : IsIso zero one add mul neg le φ ψ) {x : R} (h : φ x + φ x = 1) :
theorem iso_of_bare (R : Type u) (zero one : R) (add mul : R → R → R) (neg : R → R) (le : R → R → Prop)
theorem iso_of_field {K : Type u} [Field K] [LinearOrder K]
theorem LFunction_alt {s : ℂ} (hs : s ≠ 1) :
theorem LFunction_const {N : ℕ} [NeZero N] {s : ℂ} (hs : s ≠ 1) :
theorem map_lg {φ : R → ℝ} {whole lg : ℕ → R} {exp : R → R}
theorem model (H : RiemannHypothesis) (G : MathlibGRH)
theorem mul_parts (x y z w : ℝ) :
theorem not_trivial_zero {s : ℂ} (hs : 0 < s.re) : ¬∃ n : ℕ, s = -2 * (n + 1) := by
theorem plus_eq {plus : ℕ → ℕ → ℕ} (plus_zero : ∀ m, plus m Nat.zero = m)
theorem re_point (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by
theorem rh_real (H : RiemannHypothesis) (σ t : ℝ) (h0 : 0 < σ) (h1 : σ < 1)
theorem series_analytic {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ C) {δ : ℝ} (hδ : 0 < δ)
theorem series_bound_of_periodic {N : ℕ} (hN : 0 < N) (g : ℕ → ℂ) (hg : ∀ n, g (n + N) = g n) (n : ℕ) :
theorem series_by_parts (a e : ℕ → ℂ) (M : ℕ) :
theorem series_cpow_differentiable (n : ℕ) :
theorem series_deriv_bound {s : ℂ} (hs : 0 < s.re) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
theorem series_of_one_lt {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) {s : ℂ} (hs : 1 < s.re) :
theorem series_open (δ R : ℝ) : IsOpen ({w : ℂ | δ < w.re} ∩ Metric.ball 0 R) :=
theorem series_period_zero {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (hΦ : ∑ j, Φ j = 0) :
theorem series_periodic {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (hΦ : ∑ j, Φ j = 0) (n : ℕ) :
theorem series_step {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
theorem series_step_real {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
theorem series_sum_range {N : ℕ} [NeZero N] (Ψ : ZMod N → ℂ) :
theorem series_summable_bound (C R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
theorem series_tail {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
theorem series_tendsto_tsum {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ C) {s : ℂ}
theorem series_term_bound {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ C) {δ R : ℝ} (hδ : 0 < δ)
theorem series_term_differentiable (a : ℕ → ℂ) (n : ℕ) : Differentiable ℂ (series_term a n) :=
theorem strict_of {K : Type u} [Field K] [LinearOrder K]
theorem sum_alt : ∑ j, alt j = 0 := by
theorem sum_zmod_two (f : ZMod 2 → ℂ) : ∑ j, f j = f 0 + f 1 := by
theorem surj_of {K : Type u} [Field K] [LinearOrder K]
theorem tendsto_LFunction {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (hΦ : ∑ j, Φ j = 0) {s : ℂ} (hs : 0 < s.re) :
theorem tendsto_of_tail (A : ℕ → ℝ)
theorem term_parts (x y e c s : ℝ) :
theorem times_eq {plus times : ℕ → ℕ → ℕ} (hp : ∀ m n, plus m n = m + n)
theorem Trig.abs_sin_le {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) (hx : |x| ≤ 1 / 2) :
theorem Trig.cos_deriv {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) : HasDerivAt c (-s x) x := by
theorem Trig.cos_deriv_zero {c s : ℝ → ℝ} (T : Trig c s) : HasDerivAt c 0 0 := by
theorem Trig.cos_zero {c s : ℝ → ℝ} (T : Trig c s) : c 0 = 1 := by
theorem Trig.eq_cos_sin {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) :
theorem Trig.near_abs {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) (hx : |x| ≤ 1 / 2) :
theorem Trig.sin_deriv {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) : HasDerivAt s (c x) x := by
theorem Trig.sin_deriv_zero {c s : ℝ → ℝ} (T : Trig c s) : HasDerivAt s 1 0 := by
theorem Trig.sin_zero {c s : ℝ → ℝ} (T : Trig c s) : s 0 = 0 := by
theorem zero_of_parts (f : ℕ → ℂ) (A B : ℕ → ℝ) (c L : ℂ) (h : ∀ k, f k = (A k : ℂ) + (B k : ℂ) * c)
theorem zmod_two (x : ZMod 2) : x = 0 ∨ x = 1 := by
to statements about partial sums of Dirichlet series, in any complete ordered field. -/
universe u
variable {R : Type u} {zero one : R} {add mul : R → R → R} {neg : R → R} {le : R → R → Prop}
