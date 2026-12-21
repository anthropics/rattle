


















































































        ((congrArg (TrBase.Real.add _) (TrBase.Real.add_neg _)).trans (TrBase.Real.add_zero _)).symm
        fun e => TrBase.Real.lt_irrefl y (e ▸ k)⟩
      (Rat.cast_lt (K := ℝ)).1 (by rw [Rat.cast_abs, Rat.cast_sub]; exact hi j ij)
      (sub_le_iff_le_add'.1 (abs_sub_lt_iff.1 (h j ij _ (le_max_right k j))).1.le)
      fun h => lt_of_eq_of_lt (Setoid.symm (Cut.equiv_lim _)) (lt_of_lt_of_eq h (Cut.equiv_lim _))⟩ Cut.lift_lt
      fun h k => h.elim (fun h => TrBase.Real.lt_irrefl x (TrBase.Real.lt_trans x y x h k))
      inf := (· ⊓ ·)
      inf_le_left := Cut.inf_le_left
      inf_le_right := Cut.inf_le_right
      le_inf := Cut.le_inf } _ _ _ ⟨Cut.le_total⟩
      le_sup_left := Cut.le_sup_left
      le_sup_right := Cut.le_sup_right
      rw [← Rat.cast_sub, ← Rat.cast_abs]; exact Rat.cast_lt.2 (hi j ij)) δε⟩
      sup_le := Cut.sup_le
      · exact sub_le_iff_le_add.2 h
      · rw [sub_add_eq_add_sub, lt_sub_iff_add_lt, ← Nat.cast_succ]; exact hn
    ((TrBase.Real.rat_add n 1).trans (congrArg (TrBase.Real.add _) TrBase.Real.rat_one))
    (CauSeq.of_near _ (const abs x) near ε (Rat.cast_pos.2 ε0)).imp fun i hi j ij =>
    (congrArg₂ TrBase.Real.add (TrBase.Real.mul_comm c a) (TrBase.Real.mul_comm c b)))
    (f.2 δ δ0).imp fun i hi j ij => lt_trans (by
    (fun h => (TrBase.Real.le_iff a c).2 fun l => (TrBase.Real.le_iff b c).1 k (TrBase.Real.lt_trans c a b l h))
    _ = 0 := TrBase.Real.add_neg _
    _ = a * (0 + 0) + -(a * 0) := congrArg (· + -(a * 0)) (TrBase.Real.mul_add a _ _).symm
    _ = a * 0 + -(a * 0) := congrArg (fun z => a * z + -(a * 0)) (TrBase.Real.add_zero _)
    _ = a * 0 + a * 0 + -(a * 0) := (TrBase.Real.add_assoc _ _ _).symm
    exact (h δ δ0).imp fun i hi j ij => ((cast j).trans_lt (Rat.cast_lt.2 (hi j ij))).trans δε
    exact ⟨n, fun j nj => (hf j).trans (inv_lt_of_inv_lt₀ ε0 (hn.trans_le (Nat.cast_le.2 (nj.trans j.le_succ))))⟩
    fun e => e ▸ k
    fun h => Classical.byContradiction fun n => h.2 ((TrBase.Real.le_iff b a).2 n)⟩
    fun h => Cut.lim_eq (Setoid.trans (Cut.lift_equiv.2 h) (Cut.equiv_lim _))⟩
    h.elim (fun e => Or.inl e.le) fun h => Or.inr (le_of_lt h)
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => le_of_lt (TrBase.Real.add_lt_add a b c l)
    invFun := ofCauchy
    IsLUB s (TrBase.Real.sup (· ∈ s) hne hbdd) :=
    let ⟨δ, δ0, δε⟩ := Cut.exists_rat_pos_lt ε0
    map_add' := cauchy_add
    map_mul' := cauchy_mul }
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ε⁻¹ < n := TrBase.Real.below_whole _
    rcases lt_or_ge (x + m) n with h | h
    rw [Cut.lift_add, const_add]; exact add_equiv_add (Cut.equiv_lim _) (Cut.equiv_lim _)
    rw [Cut.lift_mul, const_mul]; exact mul_equiv_mul (Cut.equiv_lim _) (Cut.equiv_lim _)
    rw [Cut.lift_neg, const_neg]; exact neg_equiv_neg (Cut.equiv_lim _)
    rw [Rat.cast_inv, Rat.cast_natCast]; exact inv_lt_of_inv_lt₀ h hn⟩
    rw [← Cut.lift_sub, Rat.cast_abs]; rfl
    sSup s = if h : s.Nonempty ∧ BddAbove s then Classical.choose (exists_isLUB h.1 h.2) else 0 :=
    sub_lt_iff_lt_add', ← one_div, ← add_div]
    toFun := cauchy
    TrBase.Real.le_sup _ _ _ _ ⟨j, fun k jk => sub_le_comm.1 (abs_sub_lt_iff.1 (h j ij k jk)).2.le⟩
    TrBase.Real.sup_le _ _ _ _ fun x ⟨k, hk⟩ => (hk _ (le_max_left k j)).trans
    { sup := (· ⊔ ·)
    · exact ih h
    · refine ⟨n - m, ?_, ?_⟩ <;> rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    ⟨fun h => (TrBase.Real.lt_total x y).elim Or.inl fun k => Or.inr (k.resolve_right h),
    ⟨fun h => lt_of_eq_of_lt (Cut.equiv_lim _) (lt_of_lt_of_eq h (Setoid.symm (Cut.equiv_lim _))),
  (Cut.le_iff_lt_or_eq.1 h).elim
  (Cut.le_iff_lt_or_eq.1 h).resolve_left ((TrBase.Real.le_iff b a).1 k)
  (sSup_of_not_bddAbove hs).trans sSup_empty.symm
  (TrBase.Real.le_iff x y).trans
  (TrBase.Real.lt_total a b).elim (fun h => Or.inl (le_of_lt h)) fun h =>
  (TrBase.Real.mul_comm _ c).trans ((TrBase.Real.mul_add c a b).trans
  @Lattice.toLinearOrder ℝ
  __ := TrOv.Real.lattice
  __ := TrOv.Real.linearOrder
  add_assoc := TrBase.Real.add_assoc
  add_comm := TrBase.Real.add_comm
  add_le_add_left a b h c :=
  add_zero := TrBase.Real.add_zero
  by_cases h : f = 0
  calc a * 0 = a * 0 + (a * 0 + -(a * 0)) :=
  cauchy_ofCauchy cauchy
  CauSeq.ext fun _ => Rat.cast_add _ _
  CauSeq.ext fun _ => Rat.cast_max _ _
  CauSeq.ext fun _ => Rat.cast_min _ _
  CauSeq.ext fun _ => Rat.cast_mul _ _
  CauSeq.ext fun _ => Rat.cast_neg _
  CauSeq.ext fun _ => Rat.cast_sub _ _
  choose f hf using Cut.exists_rat_near x
  congrArg Neg.neg ((Cut.csSup_of_not_bddAbove _ (mt bddAbove_neg.1 hs)).trans (congrArg sSup Set.neg_empty.symm))
  const_equiv.1 (Setoid.trans (Setoid.symm (Cut.equiv_lim f)) h)
  const_lt.symm.trans <| Iff.trans
  csInf_of_not_bddBelow := Cut.csInf_of_not_bddBelow
  csSup_of_not_bddAbove := Cut.csSup_of_not_bddAbove
  Cut.lim_eq <| by rw [Cut.lift_inf]; exact inf_equiv_inf (Cut.equiv_lim _) (Cut.equiv_lim _)
  Cut.lim_eq <| by rw [Cut.lift_sup]; exact sup_equiv_sup (Cut.equiv_lim _) (Cut.equiv_lim _)
  dite_congr rfl (fun h => (Cut.isLUB_sup h.1 h.2).unique (Classical.choose_spec (exists_isLUB h.1 h.2))) fun _ => rfl
  e ▸ Cut.isLUB_sup h₁ h₂
  exact (abs_sub_le_iff.2 ⟨sub_le_comm.1 lo, sub_le_iff_le_add'.2 hi⟩).trans_lt (half_lt_self ε0)
  exact (lt_div_iff₀ n0).2 hi
  exact ⟨(n : ℚ)⁻¹, inv_pos.2 (Nat.cast_pos.2 (Nat.cast_pos.1 n0)), by
  exact ⟨CauSeq.Completion.mk ⟨f, cau⟩, Cut.lim_eq near⟩
  exact ⟨δ, δ0, h.imp fun i hi j ij => Rat.cast_le.1 (δK.le.trans (hi j ij))⟩
  exists_pair_ne := ⟨0, 1, TrOv.Real.zero_lt_one.ne⟩
  have cast (j : ℕ) : |(Cut.lift f - Cut.lift g : CauSeq ℝ abs) j| = (|(f - g : CauSeq ℚ abs) j| : ℚ) := by
  have cau : IsCauSeq abs f := fun ε ε0 =>
  have e : (q : ℝ) * q.den = q.num := (TrBase.Real.rat_mul q q.den).symm.trans (congrArg rat q.mul_den_eq_num)
  have e : sSup s = TrBase.Real.sup (· ∈ s) h₁ h₂ := dite_eq_left (And.intro h₁ h₂)
  have hi : Cut.lim f ≤ f j + ε / 2 :=
  have i : (q.den : ℝ) * (q.den : ℝ)⁻¹ = 1 := TrBase.Real.mul_inv _ (Nat.cast_ne_zero.2 q.den_nz)
  have lo : f j - ε / 2 ≤ Cut.lim f :=
  have n0 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.2 n.succ_pos
  have n0 : (0 : ℝ) < n := (inv_pos.2 h).trans hn
  have near : ∀ ε > (0 : ℝ), ∃ i, ∀ j ≥ i, |(f j : ℝ) - x| < ε := fun ε ε0 => by
  induction n with
  intCast z := rat z
  intCast_negSucc n := (congrArg rat (Int.cast_negSucc n)).trans (TrBase.Real.rat_neg _)
  intro ε ε0
  inv_zero := TrBase.Real.inv_zero
  isGLB_csInf _ := TrOv.Real.isGLB_sInf
  isLUB_csSup _ := TrOv.Real.isLUB_sSup
  isLUB_neg'.1 ((neg_neg (sSup (-s))).symm ▸ TrOv.Real.isLUB_sSup h₁.neg h₂.neg)
  le (sup S some bound) c
  le_antisymm := Cut.le_antisymm
  le_refl := Cut.le_refl
  le_trans := Cut.le_trans
  left_distrib := TrBase.Real.mul_add
  let ⟨r, h⟩ := f.bounded
  let ⟨r, h⟩ := f.bounded
  lt_iff_le_not_ge := Cut.lt_iff_le_not_ge
  mul_assoc := TrBase.Real.mul_assoc
  mul_comm := TrBase.Real.mul_comm
  mul_inv_cancel := TrBase.Real.mul_inv
  mul_one := TrBase.Real.mul_one
  mul_zero := Cut.mul_zero
  natCast n := rat n
  natCast_succ n := (congrArg rat (Nat.cast_succ n)).trans
  natCast_zero := TrBase.Real.rat_zero
  neg_add_cancel := Cut.neg_add_cancel
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  nnratCast_def := Cut.nnratCast_def
  npow := @npowRec ℝ ⟨1⟩ ⟨(· * ·)⟩
  nsmul := @nsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩
  obtain ⟨i, h⟩ := f.cauchy₃ (half_pos ε0)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -x < m := TrBase.Real.below_whole _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x + m < n := TrBase.Real.below_whole _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ε⁻¹ < n := TrBase.Real.below_whole _
  obtain ⟨z, lo, hi⟩ := Cut.exists_floor (x * (n + 1 : ℕ))
  obtain ⟨δ, δ0, δK⟩ := Cut.exists_rat_pos_lt K0
  ofCauchy.inj (by rw [ofCauchy_add, ofCauchy_cauchy, ofCauchy_cauchy, ofCauchy_cauchy])
  ofCauchy.inj (by rw [ofCauchy_inv, ofCauchy_cauchy, ofCauchy_cauchy])
  ofCauchy.inj (by rw [ofCauchy_mul, ofCauchy_cauchy, ofCauchy_cauchy, ofCauchy_cauchy])
  ofCauchy.inj (by rw [ofCauchy_neg, ofCauchy_cauchy, ofCauchy_cauchy])
  ofCauchy_cauchy t ▸ ofCauchy t.cauchy
  one_mul := Cut.one_mul
  propext ⟨ofCauchy.inj, congrArg ofCauchy⟩
  qsmul := _
  qsmul_def := fun _ _ => rfl
  Quotient.inductionOn a fun f => Cut.lim_eq <| by
  Quotient.inductionOn₂ a b fun f g => Cut.lim_eq <| by
  Quotient.inductionOn₂ a b fun f g => Cut.lim_eq <| by
  Quotient.inductionOn₂ cauchy cauchy_1 fun _ _ e => Quotient.sound (Cut.lim_lift_eq.1 e)
  Quotient.lift (fun f => Cut.lim (Cut.lift f)) (fun _ _ => Cut.lim_lift_eq.2) cauchy
  ratCast_def := Cut.ratCast_def
  refine ⟨fun h ε ε0 => (h ε (Rat.cast_pos.2 ε0)).imp fun i hi j ij => ?_, fun h ε ε0 => ?_⟩
  refine ⟨fun ⟨K, K0, h⟩ => ?_, fun ⟨K, K0, h⟩ => ⟨K, Rat.cast_pos.2 K0, h.imp fun i hi j ij => Rat.cast_le.2 (hi j ij)⟩⟩
  refine ⟨i, fun j ij => ?_⟩
  refine ⟨z / (n + 1 : ℕ), ?_⟩
  right_distrib := Cut.add_mul
  rw [Cut.ratCast_def, NNRat.num_coe, NNRat.den_coe, Int.cast_natCast]
  rw [div_eq_mul_inv, ← e, mul_assoc, i, mul_one]
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ((div_le_iff₀ n0).2 lo)),
  rw [sub_eq_add_neg, cauchy_add, cauchy_neg, sub_eq_add_neg]
  rw [← Cut.lift_sub]
  show ((q : ℚ) : ℝ) = _
  show CauSeq.Pos _ ↔ CauSeq.Pos _
  TrBase.Real.sup (fun x => ∃ i, ∀ j ≥ i, x ≤ f j) (Cut.some_below f) (Cut.some_above f)
  TrOv.Real.rec ofCauchy t
  TrOv.Real.rec ofCauchy t
  zero_add := Cut.zero_add
  zero_le_one := le_of_lt TrOv.Real.zero_lt_one
  zero_mul := Cut.zero_mul
  zsmul := @zsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩ ⟨@Neg.neg ℝ _⟩ (@nsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩)
  { equivCauchy with
  | succ n ih =>
  | zero => exact absurd (hn.trans_eq Nat.cast_zero) (neg_lt_iff_pos_add'.1 hm).not_gt
  · exact eq_inv_of_mul_eq_one_left (by rw [← ofCauchy_mul, CauSeq.Completion.inv_mul_cancel h, ofCauchy_one])
  · exact Rat.cast_lt.1 ((cast j).symm.trans_lt (hi j ij))
  · obtain ⟨δ, δ0, δε⟩ := Cut.exists_rat_pos_lt ε0
  · rw [h, CauSeq.Completion.inv_zero, ofCauchy_zero, _root_.inv_zero]
  ⟨-r, 0, fun j _ => (abs_lt.1 (h j)).1.le⟩
  ⟨cauchy, ofCauchy, ofCauchy_cauchy, cauchy_ofCauchy⟩
  ⟨congrArg cauchy, fun e => (ofCauchy_cauchy _).symm.trans ((congrArg ofCauchy e).trans (ofCauchy_cauchy _))⟩
  ⟨fun e => Cut.lift_equiv.1 (Setoid.trans (e ▸ Cut.equiv_lim _) (Setoid.symm (Cut.equiv_lim _))),
  ⟨fun h => ⟨Cut.le_iff_lt_or_eq.2 (Or.inl h), fun k => (TrBase.Real.le_iff b a).1 k h⟩,
  ⟨fun i => f i, fun _ ε0 =>
  ⟨fun s => if h : s.Nonempty ∧ BddAbove s then TrBase.Real.sup (· ∈ s) h.1 h.2 else 0⟩
  ⟨r, fun _ ⟨i, hi⟩ => (hi i le_rfl).trans (abs_lt.1 (h i)).2.le⟩
  ⟨TrBase.Real.le_sup _ hne hbdd, TrBase.Real.sup_le _ hne hbdd⟩
-- Authors: Johan Commelin, Floris van Doorn, Yaël Dillies
-- Authors: Johannes Hölzl, Mario Carneiro
-- Authors: Mario Carneiro
-- Authors: Mario Carneiro, Floris van Doorn
-- Authors: Mario Carneiro, Robert Y. Lewis
-- Authors: Yury Kudryashov
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Copyright (c) 2019 Johan Commelin. All rights reserved.
-- Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-- Copyright (c) 2021 Yury Kudryashov. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Cauchy sequences of rationals -/
/-! Mathlib's `Real` as the Dedekind reals of antt's library `reals`. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base.Real.Cut
/-! Mathlib's private operations, which some proofs name where an instance was unfolded -/
/-! The Archimedean law, and suprema -/
/-- a Cauchy sequence of rationals, as one of reals -/
/-- the limit: the supremum of what the sequence stays above from some place on -/
/-- The order comes first, so that the lattice is the one that the order gives. -/
@[reducible] def _root_.Real.Cut.linearOrder : LinearOrder ℝ :=
abbrev add : ℝ → ℝ → ℝ := TrBase.Real.add
abbrev inf : ℝ → ℝ → ℝ := TrBase.Real.min
abbrev inv' : ℝ → ℝ := TrBase.Real.inv
abbrev le (x y : ℝ) : Prop := TrBase.Real.le x y
abbrev lt : ℝ → ℝ → Prop := TrBase.Real.lt
abbrev mul : ℝ → ℝ → ℝ := TrBase.Real.mul
abbrev neg : ℝ → ℝ := TrBase.Real.neg
abbrev one : ℝ := TrBase.Real.one
abbrev sup : ℝ → ℝ → ℝ := TrBase.Real.max
abbrev zero : ℝ := TrBase.Real.zero
axiom add (x y : ℝ) : ℝ
axiom add_assoc (x y z : ℝ) : add (add x y) z = add x (add y z)
axiom add_comm (x y : ℝ) : add x y = add y x
axiom add_lt_add (x y z : ℝ) (h : lt x y) : lt (add x z) (add y z)
axiom add_neg (x : ℝ) : add x (neg x) = zero
axiom add_zero (x : ℝ) : add x zero = x
axiom below_whole (x : ℝ) : ∃ n : Nat, lt x (rat n)
axiom inv (x : ℝ) : ℝ
axiom inv_zero : inv zero = zero
axiom le (x y : ℝ) : Prop
axiom le_iff (x y : ℝ) : le x y ↔ ¬ lt y x
axiom le_min (x y z : ℝ) : le z (min x y) ↔ le z x ∧ le z y
axiom le_sup (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) (x : ℝ) (h : S x) : le x (sup S some bound)
axiom lt (x y : ℝ) : Prop
axiom lt_irrefl (x : ℝ) : ¬ lt x x
axiom lt_total (x y : ℝ) : lt x y ∨ x = y ∨ lt y x
axiom lt_trans (x y z : ℝ) (h : lt x y) (k : lt y z) : lt x z
axiom max (x y : ℝ) : ℝ
axiom max_le (x y z : ℝ) : le (max x y) z ↔ le x z ∧ le y z
axiom min (x y : ℝ) : ℝ
axiom mul (x y : ℝ) : ℝ
axiom mul_add (x y z : ℝ) : mul x (add y z) = add (mul x y) (mul x z)
axiom mul_assoc (x y z : ℝ) : mul (mul x y) z = mul x (mul y z)
axiom mul_comm (x y : ℝ) : mul x y = mul y x
axiom mul_inv (x : ℝ) (h : ¬ x = zero) : mul x (inv x) = one
axiom mul_one (x : ℝ) : mul x one = x
axiom mul_pos (x y : ℝ) (h : lt zero x) (k : lt zero y) : lt zero (mul x y)
axiom neg (x : ℝ) : ℝ
axiom one : ℝ
axiom rat (q : ℚ) : ℝ
axiom rat_add (p q : ℚ) : rat (p + q) = add (rat p) (rat q)
axiom rat_mul (p q : ℚ) : rat (p * q) = mul (rat p) (rat q)
axiom rat_neg (q : ℚ) : rat (-q) = neg (rat q)
axiom rat_one : rat 1 = one
axiom rat_zero : rat 0 = zero
axiom sup (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) : ℝ
axiom sup_le (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) (c : ℝ) (h : ∀ x, S x → le x c) :
axiom TrOv.Real : Type
axiom zero : ℝ
axiom zero_lt_one : lt zero one
def _root_.Real.Cut.lift (f : CauSeq ℚ abs) : CauSeq ℝ abs :=
def _root_.Real.Cut.lim (f : CauSeq ℝ abs) : ℝ :=
def casesOn {motive : ℝ → Sort u} (t : ℝ) (ofCauchy : ∀ cauchy, motive (TrOv.Real.ofCauchy cauchy)) : motive t :=
def cauchy (self : ℝ) : Cauchy (abs : ℚ → ℚ) := Classical.choose (Cut.ofCauchy_surjective self)
def equivCauchy : ℝ ≃ CauSeq.Completion.Cauchy (abs : ℚ → ℚ) :=
def mk (x : CauSeq ℚ abs) : ℝ := ofCauchy (CauSeq.Completion.mk x)
def ofCauchy (cauchy : Cauchy (abs : ℚ → ℚ)) : ℝ :=
def recOn {motive : ℝ → Sort u} (t : ℝ) (ofCauchy : ∀ cauchy, motive (TrOv.Real.ofCauchy cauchy)) : motive t :=
def ringEquivCauchy : ℝ ≃+* CauSeq.Completion.Cauchy (abs : ℚ → ℚ) :=
def «rec» {motive : ℝ → Sort u} (ofCauchy : ∀ cauchy, motive (TrOv.Real.ofCauchy cauchy)) (t : ℝ) : motive t :=
defines or proves. `TrOv.X` replaces `X`. `Real.ofCauchy` and `Real.cauchy` are definitions here, and each is inverse to the other. Statements and instances follow Mathlib/Basic/Real/Basic.lean and Algebra/Order/Archimedean/Real/Basic.lean, changed. -/
end TrBase.Real
end TrOv.Real
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
instance commRing : CommRing ℝ where
instance instAdd : Add ℝ := ⟨TrBase.Real.add⟩
instance instAddCommGroup : AddCommGroup ℝ := by infer_instance
instance instAddCommMonoid : AddCommMonoid ℝ := by infer_instance
instance instAddCommSemigroup : AddCommSemigroup ℝ := by infer_instance
instance instAddGroup : AddGroup ℝ := by infer_instance
instance instAddLeftCancelSemigroup : AddLeftCancelSemigroup ℝ := by infer_instance
instance instAddMonoid : AddMonoid ℝ := by infer_instance
instance instAddRightCancelSemigroup : AddRightCancelSemigroup ℝ := by infer_instance
instance instAddSemigroup : AddSemigroup ℝ := by infer_instance
instance instArchimedean : Archimedean ℝ := archimedean_iff_nat_lt.2 TrBase.Real.below_whole
instance instCommMonoid : CommMonoid ℝ := by infer_instance
instance instCommMonoidWithZero : CommMonoidWithZero ℝ := by infer_instance
instance instCommSemigroup : CommSemigroup ℝ := by infer_instance
instance instCommSemiring : CommSemiring ℝ := by infer_instance
instance instConditionallyCompleteLinearOrder : ConditionallyCompleteLinearOrder ℝ where
instance instDistribLattice : DistribLattice ℝ := @instDistribLatticeOfLinearOrder ℝ Cut.linearOrder
instance instDivInvMonoid : DivInvMonoid ℝ where
instance instDivisionRing : DivisionRing ℝ := by infer_instance
instance instField : Field ℝ where
instance instInfSet : InfSet ℝ := ⟨fun s => -sSup (-s)⟩
instance instIntCast : IntCast ℝ where intCast z := rat z
instance instInv : Inv ℝ := ⟨TrBase.Real.inv⟩
instance instIsDomain : IsDomain ℝ := IsStrictOrderedRing.isDomain
instance instIsOrderedAddMonoid : IsOrderedAddMonoid ℝ where
instance instIsOrderedCancelAddMonoid : IsOrderedCancelAddMonoid ℝ := inferInstance
instance instIsOrderedRing : IsOrderedRing ℝ := inferInstance
instance instIsStrictOrderedRing : IsStrictOrderedRing ℝ := .of_mul_pos TrBase.Real.mul_pos
instance instLE : LE ℝ := ⟨TrBase.Real.le⟩
instance instLT : LT ℝ := ⟨TrBase.Real.lt⟩
instance instMax : Max ℝ := ⟨TrBase.Real.max⟩
instance instMin : Min ℝ := ⟨TrBase.Real.min⟩
instance instMonoid : Monoid ℝ := by infer_instance
instance instMonoidWithZero : MonoidWithZero ℝ := by infer_instance
instance instMul : Mul ℝ := ⟨TrBase.Real.mul⟩
instance instNatCast : NatCast ℝ where natCast n := rat n
instance instNeg : Neg ℝ := ⟨TrBase.Real.neg⟩
instance instNNRatCast : NNRatCast ℝ where nnratCast q := rat q
instance instNontrivial : Nontrivial ℝ where
instance instOne : One ℝ := ⟨TrBase.Real.one⟩
instance instPreorder : Preorder ℝ := by infer_instance
instance instRatCast : RatCast ℝ where ratCast q := rat q
instance instRing : Ring ℝ := by infer_instance
instance instSemigroup : Semigroup ℝ := by infer_instance
instance instSemilatticeInf : SemilatticeInf ℝ := inferInstance
instance instSemilatticeSup : SemilatticeSup ℝ := inferInstance
instance instSub : Sub ℝ := ⟨fun a b => a + -b⟩
instance instSupSet : SupSet ℝ :=
instance instZero : Zero ℝ := ⟨TrBase.Real.zero⟩
instance instZeroLEOneClass : ZeroLEOneClass ℝ where
instance lattice : Lattice ℝ := inferInstance
instance leTotal_R : @Std.Total ℝ (· ≤ ·) := ⟨Cut.le_total⟩
instance linearOrder : LinearOrder ℝ := Cut.linearOrder
instance partialOrder : PartialOrder ℝ where
instance semiring : Semiring ℝ := by infer_instance
local notation "ℝ" => TrOv.Real
namespace Real end Real
namespace TrBase.Real
namespace TrOv.Real
noncomputable section
open CauSeq CauSeq.Completion _root_.Real
open scoped Classical in
open scoped Classical in
open scoped Classical in
open scoped Pointwise
open TrBase.Real (rat)
protected theorem isGLB_sInf {s : Set ℝ} (h₁ : s.Nonempty) (h₂ : BddBelow s) : IsGLB s (sInf s) :=
protected theorem isLUB_sSup {s : Set ℝ} (h₁ : s.Nonempty) (h₂ : BddAbove s) : IsLUB s (sSup s) :=
protected theorem zero_lt_one : (0 : ℝ) < 1 := TrBase.Real.zero_lt_one
set_option autoImplicit false
theorem _root_.Real.cauchy_ofCauchy (c : Cauchy (abs : ℚ → ℚ)) : (ofCauchy c).cauchy = c := ofCauchy.inj (ofCauchy_cauchy _)
theorem _root_.Real.Cut.add_mul (a b c : ℝ) : (a + b) * c = a * c + b * c :=
theorem _root_.Real.Cut.csInf_of_not_bddBelow (s : Set ℝ) (hs : ¬BddBelow s) : sInf s = sInf ∅ :=
theorem _root_.Real.Cut.csSup_of_not_bddAbove (s : Set ℝ) (hs : ¬BddAbove s) : sSup s = sSup ∅ :=
theorem _root_.Real.Cut.equiv_lim (f : CauSeq ℝ abs) : f ≈ const abs (Cut.lim f) := by
theorem _root_.Real.Cut.exists_floor (x : ℝ) : ∃ z : ℤ, (z : ℝ) ≤ x ∧ x < z + 1 := by
theorem _root_.Real.Cut.exists_rat_near (x : ℝ) (n : ℕ) : ∃ q : ℚ, |(q : ℝ) - x| < ((n + 1 : ℕ) : ℝ)⁻¹ := by
theorem _root_.Real.Cut.exists_rat_pos_lt {ε : ℝ} (h : 0 < ε) : ∃ δ : ℚ, 0 < δ ∧ (δ : ℝ) < ε := by
theorem _root_.Real.Cut.inf_le_left (a b : ℝ) : a ⊓ b ≤ a := ((TrBase.Real.le_min a b _).1 (Cut.le_refl _)).1
theorem _root_.Real.Cut.inf_le_right (a b : ℝ) : a ⊓ b ≤ b := ((TrBase.Real.le_min a b _).1 (Cut.le_refl _)).2
theorem _root_.Real.Cut.isLUB_sup {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) :
theorem _root_.Real.Cut.le_antisymm (a b : ℝ) (h : a ≤ b) (k : b ≤ a) : a = b :=
theorem _root_.Real.Cut.le_iff_lt_or_eq {x y : ℝ} : x ≤ y ↔ x < y ∨ x = y :=
theorem _root_.Real.Cut.le_inf (a b c : ℝ) (h : a ≤ b) (k : a ≤ c) : a ≤ b ⊓ c := (TrBase.Real.le_min b c a).2 ⟨h, k⟩
theorem _root_.Real.Cut.le_refl (a : ℝ) : a ≤ a := Cut.le_iff_lt_or_eq.2 (Or.inr rfl)
theorem _root_.Real.Cut.le_sup_left (a b : ℝ) : a ≤ a ⊔ b := ((TrBase.Real.max_le a b _).1 (Cut.le_refl _)).1
theorem _root_.Real.Cut.le_sup_right (a b : ℝ) : b ≤ a ⊔ b := ((TrBase.Real.max_le a b _).1 (Cut.le_refl _)).2
theorem _root_.Real.Cut.le_total (a b : ℝ) : a ≤ b ∨ b ≤ a :=
theorem _root_.Real.Cut.le_trans (a b c : ℝ) (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
theorem _root_.Real.Cut.lift_add (f g : CauSeq ℚ abs) : Cut.lift (f + g) = Cut.lift f + Cut.lift g :=
theorem _root_.Real.Cut.lift_equiv {f g : CauSeq ℚ abs} : Cut.lift f ≈ Cut.lift g ↔ f ≈ g := by
theorem _root_.Real.Cut.lift_inf (f g : CauSeq ℚ abs) : Cut.lift (f ⊓ g) = Cut.lift f ⊓ Cut.lift g :=
theorem _root_.Real.Cut.lift_lt {f g : CauSeq ℚ abs} : Cut.lift f < Cut.lift g ↔ f < g := by
theorem _root_.Real.Cut.lift_mul (f g : CauSeq ℚ abs) : Cut.lift (f * g) = Cut.lift f * Cut.lift g :=
theorem _root_.Real.Cut.lift_neg (f : CauSeq ℚ abs) : Cut.lift (-f) = -Cut.lift f :=
theorem _root_.Real.Cut.lift_sub (f g : CauSeq ℚ abs) : Cut.lift (f - g) = Cut.lift f - Cut.lift g :=
theorem _root_.Real.Cut.lift_sup (f g : CauSeq ℚ abs) : Cut.lift (f ⊔ g) = Cut.lift f ⊔ Cut.lift g :=
theorem _root_.Real.Cut.lim_eq {f : CauSeq ℝ abs} {x : ℝ} (h : f ≈ const abs x) : Cut.lim f = x :=
theorem _root_.Real.Cut.lim_lift_eq {f g : CauSeq ℚ abs} : Cut.lim (Cut.lift f) = Cut.lim (Cut.lift g) ↔ f ≈ g :=
theorem _root_.Real.Cut.lt_iff_le_not_ge (a b : ℝ) : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
theorem _root_.Real.Cut.mul_zero (a : ℝ) : a * 0 = 0 :=
theorem _root_.Real.Cut.neg_add_cancel (a : ℝ) : -a + a = 0 := (TrBase.Real.add_comm _ a).trans (TrBase.Real.add_neg a)
theorem _root_.Real.Cut.nnratCast_def (q : ℚ≥0) : (q : ℝ) = q.num / q.den := by
theorem _root_.Real.Cut.ofCauchy_surjective (x : ℝ) : ∃ c, ofCauchy c = x := by
theorem _root_.Real.Cut.one_mul (a : ℝ) : 1 * a = a := (TrBase.Real.mul_comm _ a).trans (TrBase.Real.mul_one a)
theorem _root_.Real.Cut.ratCast_def (q : ℚ) : (q : ℝ) = q.num / q.den := by
theorem _root_.Real.Cut.some_above (f : CauSeq ℝ abs) : ∃ c, ∀ x, (∃ i, ∀ j ≥ i, x ≤ f j) → x ≤ c :=
theorem _root_.Real.Cut.some_below (f : CauSeq ℝ abs) : ∃ x, ∃ i, ∀ j ≥ i, x ≤ f j :=
theorem _root_.Real.Cut.sup_le (a b c : ℝ) (h : a ≤ c) (k : b ≤ c) : a ⊔ b ≤ c := (TrBase.Real.max_le a b c).2 ⟨h, k⟩
theorem _root_.Real.Cut.zero_add (a : ℝ) : 0 + a = a := (TrBase.Real.add_comm _ a).trans (TrBase.Real.add_zero a)
theorem _root_.Real.Cut.zero_mul (a : ℝ) : 0 * a = 0 := (TrBase.Real.mul_comm _ a).trans (Cut.mul_zero a)
theorem _root_.Real.ofCauchy_cauchy (x : ℝ) : ofCauchy x.cauchy = x := Classical.choose_spec (Cut.ofCauchy_surjective x)
theorem cauchy_add : ∀ a b, (a + b : ℝ).cauchy = a.cauchy + b.cauchy := fun a b =>
theorem cauchy_intCast (z : ℤ) : (z : ℝ).cauchy = z := ofCauchy_intCast z ▸ cauchy_ofCauchy _
theorem cauchy_inv : ∀ f, (f⁻¹ : ℝ).cauchy = f.cauchy⁻¹ := fun f =>
theorem cauchy_mul : ∀ a b, (a * b : ℝ).cauchy = a.cauchy * b.cauchy := fun a b =>
theorem cauchy_natCast (n : ℕ) : (n : ℝ).cauchy = n := ofCauchy_natCast n ▸ cauchy_ofCauchy _
theorem cauchy_neg : ∀ a, (-a : ℝ).cauchy = -a.cauchy := fun a =>
theorem cauchy_nnratCast (q : ℚ≥0) : (q : ℝ).cauchy = q := ofCauchy_nnratCast q ▸ cauchy_ofCauchy _
theorem cauchy_one : (1 : ℝ).cauchy = 1 := ofCauchy_one ▸ cauchy_ofCauchy _
theorem cauchy_ratCast (q : ℚ) : (q : ℝ).cauchy = q := ofCauchy_ratCast q ▸ cauchy_ofCauchy _
theorem cauchy_sub : ∀ a b, (a - b : ℝ).cauchy = a.cauchy - b.cauchy := fun a b => by
theorem cauchy_zero : (0 : ℝ).cauchy = 0 := ofCauchy_zero ▸ cauchy_ofCauchy _
theorem exists_isLUB {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) : ∃ x, IsLUB s x := ⟨_, Cut.isLUB_sup hne hbdd⟩
theorem ext_cauchy_iff : ∀ {x y : ℝ}, x = y ↔ x.cauchy = y.cauchy :=
theorem le_def' {x y : ℝ} : x ≤ y ↔ x < y ∨ x = y := Cut.le_iff_lt_or_eq
theorem lt_cauchy {f g} : ofCauchy ⟦f⟧ < ofCauchy ⟦g⟧ ↔ f < g :=
theorem mk_const {x : ℚ} : mk (const abs x) = x := ofCauchy_ratCast x
theorem mk_eq {f g : CauSeq ℚ abs} : mk f = mk g ↔ f ≈ g := Cut.lim_lift_eq
theorem ofCauchy.inj {cauchy cauchy_1 : Cauchy (abs : ℚ → ℚ)} : ofCauchy cauchy = ofCauchy cauchy_1 → cauchy = cauchy_1 :=
theorem ofCauchy.injEq (cauchy cauchy_1 : Cauchy (abs : ℚ → ℚ)) : (ofCauchy cauchy = ofCauchy cauchy_1) = (cauchy = cauchy_1) :=
theorem ofCauchy_add (a b) : ofCauchy (a + b) = ofCauchy a + ofCauchy b :=
theorem ofCauchy_inf (a b) : ofCauchy ⟦a ⊓ b⟧ = ofCauchy ⟦a⟧ ⊓ ofCauchy ⟦b⟧ :=
theorem ofCauchy_intCast (z : ℤ) : ofCauchy z = z := ofCauchy_ratCast z
theorem ofCauchy_inv {f} : ofCauchy f⁻¹ = (ofCauchy f)⁻¹ := by
theorem ofCauchy_mul (a b) : ofCauchy (a * b) = ofCauchy a * ofCauchy b :=
theorem ofCauchy_natCast (n : ℕ) : ofCauchy n = n := ofCauchy_ratCast n
theorem ofCauchy_neg (a) : ofCauchy (-a) = -ofCauchy a :=
theorem ofCauchy_nnratCast (q : ℚ≥0) : ofCauchy q = q := ofCauchy_ratCast q
theorem ofCauchy_one : ofCauchy 1 = 1 := (ofCauchy_ratCast 1).trans TrBase.Real.rat_one
theorem ofCauchy_ratCast (q : ℚ) : ofCauchy q = q := Cut.lim_eq (Setoid.refl _)
theorem ofCauchy_sup (a b) : ofCauchy ⟦a ⊔ b⟧ = ofCauchy ⟦a⟧ ⊔ ofCauchy ⟦b⟧ :=
theorem ofCauchy_zero : ofCauchy 0 = 0 := (ofCauchy_ratCast 0).trans TrBase.Real.rat_zero
theorem ratCast_lt {x y : ℚ} : (x : ℝ) < (y : ℝ) ↔ x < y := Rat.cast_lt
theorem ringEquivCauchy_symm_apply_cauchy (cauchy : Cauchy (abs : ℚ → ℚ)) : (ringEquivCauchy.symm cauchy).cauchy = cauchy :=
theorem sSup_def (s : Set ℝ) :
theorem sSup_empty : sSup (∅ : Set ℝ) = 0 := dite_eq_right fun h => Set.not_nonempty_empty h.1
theorem sSup_of_not_bddAbove {s : Set ℝ} (hs : ¬BddAbove s) : sSup s = 0 := dite_eq_right fun h => hs h.2
universe u
