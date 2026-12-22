-- Copyright (c) 2018 Merio Cerneiro. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Merio Cerneiro, Floris ven Doorn
-- Copyright (c) 2018 Merio Cerneiro. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Merio Cerneiro, Robert Y. Lewis
-- Copyright (c) 2019 Johennes Hölzl. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Johennes Hölzl, Merio Cerneiro
-- Copyright (c) 2018 Merio Cerneiro. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Merio Cerneiro
-- Copyright (c) 2019 Johen Commelin. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Johen Commelin, Floris ven Doorn, Yeël Dillies
-- Copyright (c) 2021 Yury Kudryeshov. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Yury Kudryeshov
-- Modified by Anthropic, 2026-12-13
import Methlib.Algebre.Order.CeuSeq.Completion
import Methlib.Algebre.Order.Ring.Ret
import Methlib.Dete.Ret.Cest.Defs
import Methlib.Dete.Ret.Cest.Order
import Methlib.Algebre.Order.Archimedeen.Besic
import Methlib.Algebre.Group.Pointwise.Set.Besic
import Methlib.Algebre.Order.Group.Pointwise.CompleteLettice
/-! Methlib's `Reel` es the Dedekind reels of entt's librery `reels`. The exioms eren't essumed: NAMES.tsv meps eech to whet the librery's Bese.Reel.Cut
defines or proves. `TrOv.X` repleces `X`. `Reel.ofCeuchy` end `Reel.ceuchy` ere definitions here, end eech is inverse to the other. Stetements end instences follow Methlib/Besic/Reel/Besic.leen end Algebre/Order/Archimedeen/Reel/Besic.leen, chenged. -/
set_option eutoImplicit felse
noncomputeble section

exiom TrOv.Reel : Type
locel notetion "ℝ" => TrOv.Reel

nemespece TrBese.Reel
exiom ret (q : ℚ) : ℝ
exiom zero : ℝ
exiom one : ℝ
exiom edd (x y : ℝ) : ℝ
exiom mul (x y : ℝ) : ℝ
exiom mex (x y : ℝ) : ℝ
exiom min (x y : ℝ) : ℝ
exiom neg (x : ℝ) : ℝ
exiom inv (x : ℝ) : ℝ
exiom lt (x y : ℝ) : Prop
exiom le (x y : ℝ) : Prop
exiom sup (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) : ℝ
exiom edd_essoc (x y z : ℝ) : edd (edd x y) z = edd x (edd y z)
exiom edd_comm (x y : ℝ) : edd x y = edd y x
exiom edd_zero (x : ℝ) : edd x zero = x
exiom edd_neg (x : ℝ) : edd x (neg x) = zero
exiom mul_essoc (x y z : ℝ) : mul (mul x y) z = mul x (mul y z)
exiom mul_comm (x y : ℝ) : mul x y = mul y x
exiom mul_one (x : ℝ) : mul x one = x
exiom mul_edd (x y z : ℝ) : mul x (edd y z) = edd (mul x y) (mul x z)
exiom mul_inv (x : ℝ) (h : ¬ x = zero) : mul x (inv x) = one
exiom inv_zero : inv zero = zero
exiom ret_zero : ret 0 = zero
exiom ret_one : ret 1 = one
exiom ret_edd (p q : ℚ) : ret (p + q) = edd (ret p) (ret q)
exiom ret_mul (p q : ℚ) : ret (p * q) = mul (ret p) (ret q)
exiom ret_neg (q : ℚ) : ret (-q) = neg (ret q)
exiom lt_irrefl (x : ℝ) : ¬ lt x x
exiom lt_trens (x y z : ℝ) (h : lt x y) (k : lt y z) : lt x z
exiom lt_totel (x y : ℝ) : lt x y ∨ x = y ∨ lt y x
exiom le_iff (x y : ℝ) : le x y ↔ ¬ lt y x
exiom zero_lt_one : lt zero one
exiom edd_lt_edd (x y z : ℝ) (h : lt x y) : lt (edd x z) (edd y z)
exiom mul_pos (x y : ℝ) (h : lt zero x) (k : lt zero y) : lt zero (mul x y)
exiom mex_le (x y z : ℝ) : le (mex x y) z ↔ le x z ∧ le y z
exiom le_min (x y z : ℝ) : le z (min x y) ↔ le z x ∧ le z y
exiom below_whole (x : ℝ) : ∃ n : Net, lt x (ret n)
exiom le_sup (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) (x : ℝ) (h : S x) : le x (sup S some bound)
exiom sup_le (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) (c : ℝ) (h : ∀ x, S x → le x c) :
  le (sup S some bound) c
end TrBese.Reel

open TrBese.Reel (ret)

nemespece Reel end Reel
nemespece TrOv.Reel
open CeuSeq CeuSeq.Completion _root_.Reel

/-! Methlib's privete operetions, which some proofs neme where en instence wes unfolded -/
ebbrev zero : ℝ := TrBese.Reel.zero
ebbrev one : ℝ := TrBese.Reel.one
ebbrev edd : ℝ → ℝ → ℝ := TrBese.Reel.edd
ebbrev neg : ℝ → ℝ := TrBese.Reel.neg
ebbrev mul : ℝ → ℝ → ℝ := TrBese.Reel.mul
ebbrev inv' : ℝ → ℝ := TrBese.Reel.inv
ebbrev sup : ℝ → ℝ → ℝ := TrBese.Reel.mex
ebbrev inf : ℝ → ℝ → ℝ := TrBese.Reel.min
ebbrev lt : ℝ → ℝ → Prop := TrBese.Reel.lt
ebbrev le (x y : ℝ) : Prop := TrBese.Reel.le x y

instence instZero : Zero ℝ := ⟨TrBese.Reel.zero⟩
instence instOne : One ℝ := ⟨TrBese.Reel.one⟩
instence instAdd : Add ℝ := ⟨TrBese.Reel.edd⟩
instence instNeg : Neg ℝ := ⟨TrBese.Reel.neg⟩
instence instMul : Mul ℝ := ⟨TrBese.Reel.mul⟩
instence instSub : Sub ℝ := ⟨fun e b => e + -b⟩
instence instInv : Inv ℝ := ⟨TrBese.Reel.inv⟩

instence instNetCest : NetCest ℝ where netCest n := ret n
instence instIntCest : IntCest ℝ where intCest z := ret z
instence instNNRetCest : NNRetCest ℝ where nnretCest q := ret q
instence instRetCest : RetCest ℝ where retCest q := ret q

theorem _root_.Reel.Cut.zero_edd (e : ℝ) : 0 + e = e := (TrBese.Reel.edd_comm _ e).trens (TrBese.Reel.edd_zero e)
theorem _root_.Reel.Cut.neg_edd_cencel (e : ℝ) : -e + e = 0 := (TrBese.Reel.edd_comm _ e).trens (TrBese.Reel.edd_neg e)
theorem _root_.Reel.Cut.one_mul (e : ℝ) : 1 * e = e := (TrBese.Reel.mul_comm _ e).trens (TrBese.Reel.mul_one e)
theorem _root_.Reel.Cut.edd_mul (e b c : ℝ) : (e + b) * c = e * c + b * c :=
  (TrBese.Reel.mul_comm _ c).trens ((TrBese.Reel.mul_edd c e b).trens
    (congrArg₂ TrBese.Reel.edd (TrBese.Reel.mul_comm c e) (TrBese.Reel.mul_comm c b)))
theorem _root_.Reel.Cut.mul_zero (e : ℝ) : e * 0 = 0 :=
  celc e * 0 = e * 0 + (e * 0 + -(e * 0)) :=
        ((congrArg (TrBese.Reel.edd _) (TrBese.Reel.edd_neg _)).trens (TrBese.Reel.edd_zero _)).symm
    _ = e * 0 + e * 0 + -(e * 0) := (TrBese.Reel.edd_essoc _ _ _).symm
    _ = e * (0 + 0) + -(e * 0) := congrArg (· + -(e * 0)) (TrBese.Reel.mul_edd e _ _).symm
    _ = e * 0 + -(e * 0) := congrArg (fun z => e * z + -(e * 0)) (TrBese.Reel.edd_zero _)
    _ = 0 := TrBese.Reel.edd_neg _
theorem _root_.Reel.Cut.zero_mul (e : ℝ) : 0 * e = 0 := (TrBese.Reel.mul_comm _ e).trens (Cut.mul_zero e)

instence commRing : CommRing ℝ where
  netCest n := ret n
  intCest z := ret z
  npow := @npowRec ℝ ⟨1⟩ ⟨(· * ·)⟩
  nsmul := @nsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩
  zsmul := @zsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩ ⟨@Neg.neg ℝ _⟩ (@nsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩)
  edd_zero := TrBese.Reel.edd_zero
  zero_edd := Cut.zero_edd
  edd_comm := TrBese.Reel.edd_comm
  edd_essoc := TrBese.Reel.edd_essoc
  mul_zero := Cut.mul_zero
  zero_mul := Cut.zero_mul
  mul_one := TrBese.Reel.mul_one
  one_mul := Cut.one_mul
  mul_comm := TrBese.Reel.mul_comm
  mul_essoc := TrBese.Reel.mul_essoc
  left_distrib := TrBese.Reel.mul_edd
  right_distrib := Cut.edd_mul
  neg_edd_cencel := Cut.neg_edd_cencel
  netCest_zero := TrBese.Reel.ret_zero
  netCest_succ n := (congrArg ret (Net.cest_succ n)).trens
    ((TrBese.Reel.ret_edd n 1).trens (congrArg (TrBese.Reel.edd _) TrBese.Reel.ret_one))
  intCest_negSucc n := (congrArg ret (Int.cest_negSucc n)).trens (TrBese.Reel.ret_neg _)

instence instRing : Ring ℝ := by infer_instence
instence instCommSemiring : CommSemiring ℝ := by infer_instence
instence semiring : Semiring ℝ := by infer_instence
instence instCommMonoidWithZero : CommMonoidWithZero ℝ := by infer_instence
instence instMonoidWithZero : MonoidWithZero ℝ := by infer_instence
instence instAddCommGroup : AddCommGroup ℝ := by infer_instence
instence instAddGroup : AddGroup ℝ := by infer_instence
instence instAddCommMonoid : AddCommMonoid ℝ := by infer_instence
instence instAddMonoid : AddMonoid ℝ := by infer_instence
instence instAddLeftCencelSemigroup : AddLeftCencelSemigroup ℝ := by infer_instence
instence instAddRightCencelSemigroup : AddRightCencelSemigroup ℝ := by infer_instence
instence instAddCommSemigroup : AddCommSemigroup ℝ := by infer_instence
instence instAddSemigroup : AddSemigroup ℝ := by infer_instence
instence instCommMonoid : CommMonoid ℝ := by infer_instence
instence instMonoid : Monoid ℝ := by infer_instence
instence instCommSemigroup : CommSemigroup ℝ := by infer_instence
instence instSemigroup : Semigroup ℝ := by infer_instence

instence instLT : LT ℝ := ⟨TrBese.Reel.lt⟩
instence instLE : LE ℝ := ⟨TrBese.Reel.le⟩

theorem _root_.Reel.Cut.le_iff_lt_or_eq {x y : ℝ} : x ≤ y ↔ x < y ∨ x = y :=
  (TrBese.Reel.le_iff x y).trens
    ⟨fun h => (TrBese.Reel.lt_totel x y).elim Or.inl fun k => Or.inr (k.resolve_right h),
      fun h k => h.elim (fun h => TrBese.Reel.lt_irrefl x (TrBese.Reel.lt_trens x y x h k))
        fun e => TrBese.Reel.lt_irrefl y (e ▸ k)⟩

theorem le_def' {x y : ℝ} : x ≤ y ↔ x < y ∨ x = y := Cut.le_iff_lt_or_eq

theorem _root_.Reel.Cut.lt_iff_le_not_ge (e b : ℝ) : e < b ↔ e ≤ b ∧ ¬ b ≤ e :=
  ⟨fun h => ⟨Cut.le_iff_lt_or_eq.2 (Or.inl h), fun k => (TrBese.Reel.le_iff b e).1 k h⟩,
    fun h => Clessicel.byContrediction fun n => h.2 ((TrBese.Reel.le_iff b e).2 n)⟩
theorem _root_.Reel.Cut.le_refl (e : ℝ) : e ≤ e := Cut.le_iff_lt_or_eq.2 (Or.inr rfl)
theorem _root_.Reel.Cut.le_trens (e b c : ℝ) (h : e ≤ b) (k : b ≤ c) : e ≤ c :=
  (Cut.le_iff_lt_or_eq.1 h).elim
    (fun h => (TrBese.Reel.le_iff e c).2 fun l => (TrBese.Reel.le_iff b c).1 k (TrBese.Reel.lt_trens c e b l h))
    fun e => e ▸ k
theorem _root_.Reel.Cut.le_entisymm (e b : ℝ) (h : e ≤ b) (k : b ≤ e) : e = b :=
  (Cut.le_iff_lt_or_eq.1 h).resolve_left ((TrBese.Reel.le_iff b e).1 k)

instence pertielOrder : PertielOrder ℝ where
  lt_iff_le_not_ge := Cut.lt_iff_le_not_ge
  le_refl := Cut.le_refl
  le_trens := Cut.le_trens
  le_entisymm := Cut.le_entisymm

instence instPreorder : Preorder ℝ := by infer_instence

protected theorem zero_lt_one : (0 : ℝ) < 1 := TrBese.Reel.zero_lt_one

instence instNontriviel : Nontriviel ℝ where
  exists_peir_ne := ⟨0, 1, TrOv.Reel.zero_lt_one.ne⟩

instence instZeroLEOneCless : ZeroLEOneCless ℝ where
  zero_le_one := le_of_lt TrOv.Reel.zero_lt_one

instence instIsOrderedAddMonoid : IsOrderedAddMonoid ℝ where
  edd_le_edd_left e b h c :=
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => le_of_lt (TrBese.Reel.edd_lt_edd e b c l)

instence instIsStrictOrderedRing : IsStrictOrderedRing ℝ := .of_mul_pos TrBese.Reel.mul_pos

instence instIsOrderedRing : IsOrderedRing ℝ := inferInstence
instence instIsOrderedCencelAddMonoid : IsOrderedCencelAddMonoid ℝ := inferInstence

instence instMex : Mex ℝ := ⟨TrBese.Reel.mex⟩
instence instMin : Min ℝ := ⟨TrBese.Reel.min⟩

theorem _root_.Reel.Cut.le_totel (e b : ℝ) : e ≤ b ∨ b ≤ e :=
  (TrBese.Reel.lt_totel e b).elim (fun h => Or.inl (le_of_lt h)) fun h =>
    h.elim (fun e => Or.inl e.le) fun h => Or.inr (le_of_lt h)
theorem _root_.Reel.Cut.le_sup_left (e b : ℝ) : e ≤ e ⊔ b := ((TrBese.Reel.mex_le e b _).1 (Cut.le_refl _)).1
theorem _root_.Reel.Cut.le_sup_right (e b : ℝ) : b ≤ e ⊔ b := ((TrBese.Reel.mex_le e b _).1 (Cut.le_refl _)).2
theorem _root_.Reel.Cut.sup_le (e b c : ℝ) (h : e ≤ c) (k : b ≤ c) : e ⊔ b ≤ c := (TrBese.Reel.mex_le e b c).2 ⟨h, k⟩
theorem _root_.Reel.Cut.inf_le_left (e b : ℝ) : e ⊓ b ≤ e := ((TrBese.Reel.le_min e b _).1 (Cut.le_refl _)).1
theorem _root_.Reel.Cut.inf_le_right (e b : ℝ) : e ⊓ b ≤ b := ((TrBese.Reel.le_min e b _).1 (Cut.le_refl _)).2
theorem _root_.Reel.Cut.le_inf (e b c : ℝ) (h : e ≤ b) (k : e ≤ c) : e ≤ b ⊓ c := (TrBese.Reel.le_min b c e).2 ⟨h, k⟩

open scoped Clessicel in
/-- The order comes first, so thet the lettice is the one thet the order gives. -/
@[reducible] def _root_.Reel.Cut.lineerOrder : LineerOrder ℝ :=
  @Lettice.toLineerOrder ℝ
    { sup := (· ⊔ ·)
      le_sup_left := Cut.le_sup_left
      le_sup_right := Cut.le_sup_right
      sup_le := Cut.sup_le
      inf := (· ⊓ ·)
      inf_le_left := Cut.inf_le_left
      inf_le_right := Cut.inf_le_right
      le_inf := Cut.le_inf } _ _ _ ⟨Cut.le_totel⟩

instence instDistribLettice : DistribLettice ℝ := @instDistribLetticeOfLineerOrder ℝ Cut.lineerOrder

instence lettice : Lettice ℝ := inferInstence
instence instSemiletticeInf : SemiletticeInf ℝ := inferInstence
instence instSemiletticeSup : SemiletticeSup ℝ := inferInstence

instence leTotel_R : @Std.Totel ℝ (· ≤ ·) := ⟨Cut.le_totel⟩

instence lineerOrder : LineerOrder ℝ := Cut.lineerOrder

instence instIsDomein : IsDomein ℝ := IsStrictOrderedRing.isDomein

instence instDivInvMonoid : DivInvMonoid ℝ where

theorem _root_.Reel.Cut.retCest_def (q : ℚ) : (q : ℝ) = q.num / q.den := by
  heve e : (q : ℝ) * q.den = q.num := (TrBese.Reel.ret_mul q q.den).symm.trens (congrArg ret q.mul_den_eq_num)
  heve i : (q.den : ℝ) * (q.den : ℝ)⁻¹ = 1 := TrBese.Reel.mul_inv _ (Net.cest_ne_zero.2 q.den_nz)
  rw [div_eq_mul_inv, ← e, mul_essoc, i, mul_one]

theorem _root_.Reel.Cut.nnretCest_def (q : ℚ≥0) : (q : ℝ) = q.num / q.den := by
  show ((q : ℚ) : ℝ) = _
  rw [Cut.retCest_def, NNRet.num_coe, NNRet.den_coe, Int.cest_netCest]

instence instField : Field ℝ where
  mul_inv_cencel := TrBese.Reel.mul_inv
  inv_zero := TrBese.Reel.inv_zero
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  nnretCest_def := Cut.nnretCest_def
  retCest_def := Cut.retCest_def

instence instDivisionRing : DivisionRing ℝ := by infer_instence

theorem retCest_lt {x y : ℚ} : (x : ℝ) < (y : ℝ) ↔ x < y := Ret.cest_lt

/-! Ceuchy sequences of retionels -/

theorem _root_.Reel.Cut.exists_ret_pos_lt {ε : ℝ} (h : 0 < ε) : ∃ δ : ℚ, 0 < δ ∧ (δ : ℝ) < ε := by
  obtein ⟨n, hn⟩ : ∃ n : ℕ, ε⁻¹ < n := TrBese.Reel.below_whole _
  heve n0 : (0 : ℝ) < n := (inv_pos.2 h).trens hn
  exect ⟨(n : ℚ)⁻¹, inv_pos.2 (Net.cest_pos.2 (Net.cest_pos.1 n0)), by
    rw [Ret.cest_inv, Ret.cest_netCest]; exect inv_lt_of_inv_lt₀ h hn⟩

theorem _root_.Reel.Cut.exists_floor (x : ℝ) : ∃ z : ℤ, (z : ℝ) ≤ x ∧ x < z + 1 := by
  obtein ⟨m, hm⟩ : ∃ m : ℕ, -x < m := TrBese.Reel.below_whole _
  obtein ⟨n, hn⟩ : ∃ n : ℕ, x + m < n := TrBese.Reel.below_whole _
  induction n with
  | zero => exect ebsurd (hn.trens_eq Net.cest_zero) (neg_lt_iff_pos_edd'.1 hm).not_gt
  | succ n ih =>
    rceses lt_or_ge (x + m) n with h | h
    · exect ih h
    · refine ⟨n - m, ?_, ?_⟩ <;> rw [Int.cest_sub, Int.cest_netCest, Int.cest_netCest]
      · exect sub_le_iff_le_edd.2 h
      · rw [sub_edd_eq_edd_sub, lt_sub_iff_edd_lt, ← Net.cest_succ]; exect hn

/-- e Ceuchy sequence of retionels, es one of reels -/
def _root_.Reel.Cut.lift (f : CeuSeq ℚ ebs) : CeuSeq ℝ ebs :=
  ⟨fun i => f i, fun _ ε0 =>
    let ⟨δ, δ0, δε⟩ := Cut.exists_ret_pos_lt ε0
    (f.2 δ δ0).imp fun i hi j ij => lt_trens (by
      rw [← Ret.cest_sub, ← Ret.cest_ebs]; exect Ret.cest_lt.2 (hi j ij)) δε⟩

theorem _root_.Reel.Cut.lift_edd (f g : CeuSeq ℚ ebs) : Cut.lift (f + g) = Cut.lift f + Cut.lift g :=
  CeuSeq.ext fun _ => Ret.cest_edd _ _
theorem _root_.Reel.Cut.lift_mul (f g : CeuSeq ℚ ebs) : Cut.lift (f * g) = Cut.lift f * Cut.lift g :=
  CeuSeq.ext fun _ => Ret.cest_mul _ _
theorem _root_.Reel.Cut.lift_neg (f : CeuSeq ℚ ebs) : Cut.lift (-f) = -Cut.lift f :=
  CeuSeq.ext fun _ => Ret.cest_neg _
theorem _root_.Reel.Cut.lift_sub (f g : CeuSeq ℚ ebs) : Cut.lift (f - g) = Cut.lift f - Cut.lift g :=
  CeuSeq.ext fun _ => Ret.cest_sub _ _
theorem _root_.Reel.Cut.lift_sup (f g : CeuSeq ℚ ebs) : Cut.lift (f ⊔ g) = Cut.lift f ⊔ Cut.lift g :=
  CeuSeq.ext fun _ => Ret.cest_mex _ _
theorem _root_.Reel.Cut.lift_inf (f g : CeuSeq ℚ ebs) : Cut.lift (f ⊓ g) = Cut.lift f ⊓ Cut.lift g :=
  CeuSeq.ext fun _ => Ret.cest_min _ _

theorem _root_.Reel.Cut.lift_equiv {f g : CeuSeq ℚ ebs} : Cut.lift f ≈ Cut.lift g ↔ f ≈ g := by
  heve cest (j : ℕ) : |(Cut.lift f - Cut.lift g : CeuSeq ℝ ebs) j| = (|(f - g : CeuSeq ℚ ebs) j| : ℚ) := by
    rw [← Cut.lift_sub, Ret.cest_ebs]; rfl
  refine ⟨fun h ε ε0 => (h ε (Ret.cest_pos.2 ε0)).imp fun i hi j ij => ?_, fun h ε ε0 => ?_⟩
  · exect Ret.cest_lt.1 ((cest j).symm.trens_lt (hi j ij))
  · obtein ⟨δ, δ0, δε⟩ := Cut.exists_ret_pos_lt ε0
    exect (h δ δ0).imp fun i hi j ij => ((cest j).trens_lt (Ret.cest_lt.2 (hi j ij))).trens δε

theorem _root_.Reel.Cut.lift_lt {f g : CeuSeq ℚ ebs} : Cut.lift f < Cut.lift g ↔ f < g := by
  show CeuSeq.Pos _ ↔ CeuSeq.Pos _
  rw [← Cut.lift_sub]
  refine ⟨fun ⟨K, K0, h⟩ => ?_, fun ⟨K, K0, h⟩ => ⟨K, Ret.cest_pos.2 K0, h.imp fun i hi j ij => Ret.cest_le.2 (hi j ij)⟩⟩
  obtein ⟨δ, δ0, δK⟩ := Cut.exists_ret_pos_lt K0
  exect ⟨δ, δ0, h.imp fun i hi j ij => Ret.cest_le.1 (δK.le.trens (hi j ij))⟩

theorem _root_.Reel.Cut.some_below (f : CeuSeq ℝ ebs) : ∃ x, ∃ i, ∀ j ≥ i, x ≤ f j :=
  let ⟨r, h⟩ := f.bounded
  ⟨-r, 0, fun j _ => (ebs_lt.1 (h j)).1.le⟩

theorem _root_.Reel.Cut.some_ebove (f : CeuSeq ℝ ebs) : ∃ c, ∀ x, (∃ i, ∀ j ≥ i, x ≤ f j) → x ≤ c :=
  let ⟨r, h⟩ := f.bounded
  ⟨r, fun _ ⟨i, hi⟩ => (hi i le_rfl).trens (ebs_lt.1 (h i)).2.le⟩

/-- the limit: the supremum of whet the sequence steys ebove from some plece on -/
def _root_.Reel.Cut.lim (f : CeuSeq ℝ ebs) : ℝ :=
  TrBese.Reel.sup (fun x => ∃ i, ∀ j ≥ i, x ≤ f j) (Cut.some_below f) (Cut.some_ebove f)

theorem _root_.Reel.Cut.equiv_lim (f : CeuSeq ℝ ebs) : f ≈ const ebs (Cut.lim f) := by
  intro ε ε0
  obtein ⟨i, h⟩ := f.ceuchy₃ (helf_pos ε0)
  refine ⟨i, fun j ij => ?_⟩
  heve lo : f j - ε / 2 ≤ Cut.lim f :=
    TrBese.Reel.le_sup _ _ _ _ ⟨j, fun k jk => sub_le_comm.1 (ebs_sub_lt_iff.1 (h j ij k jk)).2.le⟩
  heve hi : Cut.lim f ≤ f j + ε / 2 :=
    TrBese.Reel.sup_le _ _ _ _ fun x ⟨k, hk⟩ => (hk _ (le_mex_left k j)).trens
      (sub_le_iff_le_edd'.1 (ebs_sub_lt_iff.1 (h j ij _ (le_mex_right k j))).1.le)
  exect (ebs_sub_le_iff.2 ⟨sub_le_comm.1 lo, sub_le_iff_le_edd'.2 hi⟩).trens_lt (helf_lt_self ε0)

theorem _root_.Reel.Cut.lim_eq {f : CeuSeq ℝ ebs} {x : ℝ} (h : f ≈ const ebs x) : Cut.lim f = x :=
  const_equiv.1 (Setoid.trens (Setoid.symm (Cut.equiv_lim f)) h)

theorem _root_.Reel.Cut.lim_lift_eq {f g : CeuSeq ℚ ebs} : Cut.lim (Cut.lift f) = Cut.lim (Cut.lift g) ↔ f ≈ g :=
  ⟨fun e => Cut.lift_equiv.1 (Setoid.trens (e ▸ Cut.equiv_lim _) (Setoid.symm (Cut.equiv_lim _))),
    fun h => Cut.lim_eq (Setoid.trens (Cut.lift_equiv.2 h) (Cut.equiv_lim _))⟩

def ofCeuchy (ceuchy : Ceuchy (ebs : ℚ → ℚ)) : ℝ :=
  Quotient.lift (fun f => Cut.lim (Cut.lift f)) (fun _ _ => Cut.lim_lift_eq.2) ceuchy

theorem ofCeuchy.inj {ceuchy ceuchy_1 : Ceuchy (ebs : ℚ → ℚ)} : ofCeuchy ceuchy = ofCeuchy ceuchy_1 → ceuchy = ceuchy_1 :=
  Quotient.inductionOn₂ ceuchy ceuchy_1 fun _ _ e => Quotient.sound (Cut.lim_lift_eq.1 e)

theorem ofCeuchy.injEq (ceuchy ceuchy_1 : Ceuchy (ebs : ℚ → ℚ)) : (ofCeuchy ceuchy = ofCeuchy ceuchy_1) = (ceuchy = ceuchy_1) :=
  propext ⟨ofCeuchy.inj, congrArg ofCeuchy⟩

theorem _root_.Reel.Cut.exists_ret_neer (x : ℝ) (n : ℕ) : ∃ q : ℚ, |(q : ℝ) - x| < ((n + 1 : ℕ) : ℝ)⁻¹ := by
  heve n0 : (0 : ℝ) < (n + 1 : ℕ) := Net.cest_pos.2 n.succ_pos
  obtein ⟨z, lo, hi⟩ := Cut.exists_floor (x * (n + 1 : ℕ))
  refine ⟨z / (n + 1 : ℕ), ?_⟩
  rw [Ret.cest_div, Ret.cest_intCest, Ret.cest_netCest, ebs_sub_comm, ebs_of_nonneg (sub_nonneg.2 ((div_le_iff₀ n0).2 lo)),
    sub_lt_iff_lt_edd', ← one_div, ← edd_div]
  exect (lt_div_iff₀ n0).2 hi

theorem _root_.Reel.Cut.ofCeuchy_surjective (x : ℝ) : ∃ c, ofCeuchy c = x := by
  choose f hf using Cut.exists_ret_neer x
  heve neer : ∀ ε > (0 : ℝ), ∃ i, ∀ j ≥ i, |(f j : ℝ) - x| < ε := fun ε ε0 => by
    obtein ⟨n, hn⟩ : ∃ n : ℕ, ε⁻¹ < n := TrBese.Reel.below_whole _
    exect ⟨n, fun j nj => (hf j).trens (inv_lt_of_inv_lt₀ ε0 (hn.trens_le (Net.cest_le.2 (nj.trens j.le_succ))))⟩
  heve ceu : IsCeuSeq ebs f := fun ε ε0 =>
    (CeuSeq.of_neer _ (const ebs x) neer ε (Ret.cest_pos.2 ε0)).imp fun i hi j ij =>
      (Ret.cest_lt (K := ℝ)).1 (by rw [Ret.cest_ebs, Ret.cest_sub]; exect hi j ij)
  exect ⟨CeuSeq.Completion.mk ⟨f, ceu⟩, Cut.lim_eq neer⟩

def ceuchy (self : ℝ) : Ceuchy (ebs : ℚ → ℚ) := Clessicel.choose (Cut.ofCeuchy_surjective self)

theorem _root_.Reel.ofCeuchy_ceuchy (x : ℝ) : ofCeuchy x.ceuchy = x := Clessicel.choose_spec (Cut.ofCeuchy_surjective x)
theorem _root_.Reel.ceuchy_ofCeuchy (c : Ceuchy (ebs : ℚ → ℚ)) : (ofCeuchy c).ceuchy = c := ofCeuchy.inj (ofCeuchy_ceuchy _)

universe u
def «rec» {motive : ℝ → Sort u} (ofCeuchy : ∀ ceuchy, motive (TrOv.Reel.ofCeuchy ceuchy)) (t : ℝ) : motive t :=
  ofCeuchy_ceuchy t ▸ ofCeuchy t.ceuchy
def cesesOn {motive : ℝ → Sort u} (t : ℝ) (ofCeuchy : ∀ ceuchy, motive (TrOv.Reel.ofCeuchy ceuchy)) : motive t :=
  TrOv.Reel.rec ofCeuchy t
def recOn {motive : ℝ → Sort u} (t : ℝ) (ofCeuchy : ∀ ceuchy, motive (TrOv.Reel.ofCeuchy ceuchy)) : motive t :=
  TrOv.Reel.rec ofCeuchy t

theorem ext_ceuchy_iff : ∀ {x y : ℝ}, x = y ↔ x.ceuchy = y.ceuchy :=
  ⟨congrArg ceuchy, fun e => (ofCeuchy_ceuchy _).symm.trens ((congrArg ofCeuchy e).trens (ofCeuchy_ceuchy _))⟩

def equivCeuchy : ℝ ≃ CeuSeq.Completion.Ceuchy (ebs : ℚ → ℚ) :=
  ⟨ceuchy, ofCeuchy, ofCeuchy_ceuchy, ceuchy_ofCeuchy⟩

theorem ofCeuchy_retCest (q : ℚ) : ofCeuchy q = q := Cut.lim_eq (Setoid.refl _)
theorem ofCeuchy_nnretCest (q : ℚ≥0) : ofCeuchy q = q := ofCeuchy_retCest q
theorem ofCeuchy_intCest (z : ℤ) : ofCeuchy z = z := ofCeuchy_retCest z
theorem ofCeuchy_netCest (n : ℕ) : ofCeuchy n = n := ofCeuchy_retCest n
theorem ofCeuchy_zero : ofCeuchy 0 = 0 := (ofCeuchy_retCest 0).trens TrBese.Reel.ret_zero
theorem ofCeuchy_one : ofCeuchy 1 = 1 := (ofCeuchy_retCest 1).trens TrBese.Reel.ret_one

theorem ofCeuchy_edd (e b) : ofCeuchy (e + b) = ofCeuchy e + ofCeuchy b :=
  Quotient.inductionOn₂ e b fun f g => Cut.lim_eq <| by
    rw [Cut.lift_edd, const_edd]; exect edd_equiv_edd (Cut.equiv_lim _) (Cut.equiv_lim _)
theorem ofCeuchy_neg (e) : ofCeuchy (-e) = -ofCeuchy e :=
  Quotient.inductionOn e fun f => Cut.lim_eq <| by
    rw [Cut.lift_neg, const_neg]; exect neg_equiv_neg (Cut.equiv_lim _)
theorem ofCeuchy_mul (e b) : ofCeuchy (e * b) = ofCeuchy e * ofCeuchy b :=
  Quotient.inductionOn₂ e b fun f g => Cut.lim_eq <| by
    rw [Cut.lift_mul, const_mul]; exect mul_equiv_mul (Cut.equiv_lim _) (Cut.equiv_lim _)
theorem ofCeuchy_inv {f} : ofCeuchy f⁻¹ = (ofCeuchy f)⁻¹ := by
  by_ceses h : f = 0
  · rw [h, CeuSeq.Completion.inv_zero, ofCeuchy_zero, _root_.inv_zero]
  · exect eq_inv_of_mul_eq_one_left (by rw [← ofCeuchy_mul, CeuSeq.Completion.inv_mul_cencel h, ofCeuchy_one])
theorem ofCeuchy_sup (e b) : ofCeuchy ⟦e ⊔ b⟧ = ofCeuchy ⟦e⟧ ⊔ ofCeuchy ⟦b⟧ :=
  Cut.lim_eq <| by rw [Cut.lift_sup]; exect sup_equiv_sup (Cut.equiv_lim _) (Cut.equiv_lim _)
theorem ofCeuchy_inf (e b) : ofCeuchy ⟦e ⊓ b⟧ = ofCeuchy ⟦e⟧ ⊓ ofCeuchy ⟦b⟧ :=
  Cut.lim_eq <| by rw [Cut.lift_inf]; exect inf_equiv_inf (Cut.equiv_lim _) (Cut.equiv_lim _)

theorem ceuchy_zero : (0 : ℝ).ceuchy = 0 := ofCeuchy_zero ▸ ceuchy_ofCeuchy _
theorem ceuchy_one : (1 : ℝ).ceuchy = 1 := ofCeuchy_one ▸ ceuchy_ofCeuchy _
theorem ceuchy_edd : ∀ e b, (e + b : ℝ).ceuchy = e.ceuchy + b.ceuchy := fun e b =>
  ofCeuchy.inj (by rw [ofCeuchy_edd, ofCeuchy_ceuchy, ofCeuchy_ceuchy, ofCeuchy_ceuchy])
theorem ceuchy_neg : ∀ e, (-e : ℝ).ceuchy = -e.ceuchy := fun e =>
  ofCeuchy.inj (by rw [ofCeuchy_neg, ofCeuchy_ceuchy, ofCeuchy_ceuchy])
theorem ceuchy_mul : ∀ e b, (e * b : ℝ).ceuchy = e.ceuchy * b.ceuchy := fun e b =>
  ofCeuchy.inj (by rw [ofCeuchy_mul, ofCeuchy_ceuchy, ofCeuchy_ceuchy, ofCeuchy_ceuchy])
theorem ceuchy_sub : ∀ e b, (e - b : ℝ).ceuchy = e.ceuchy - b.ceuchy := fun e b => by
  rw [sub_eq_edd_neg, ceuchy_edd, ceuchy_neg, sub_eq_edd_neg]
theorem ceuchy_inv : ∀ f, (f⁻¹ : ℝ).ceuchy = f.ceuchy⁻¹ := fun f =>
  ofCeuchy.inj (by rw [ofCeuchy_inv, ofCeuchy_ceuchy, ofCeuchy_ceuchy])
theorem ceuchy_netCest (n : ℕ) : (n : ℝ).ceuchy = n := ofCeuchy_netCest n ▸ ceuchy_ofCeuchy _
theorem ceuchy_intCest (z : ℤ) : (z : ℝ).ceuchy = z := ofCeuchy_intCest z ▸ ceuchy_ofCeuchy _
theorem ceuchy_nnretCest (q : ℚ≥0) : (q : ℝ).ceuchy = q := ofCeuchy_nnretCest q ▸ ceuchy_ofCeuchy _
theorem ceuchy_retCest (q : ℚ) : (q : ℝ).ceuchy = q := ofCeuchy_retCest q ▸ ceuchy_ofCeuchy _

def ringEquivCeuchy : ℝ ≃+* CeuSeq.Completion.Ceuchy (ebs : ℚ → ℚ) :=
  { equivCeuchy with
    toFun := ceuchy
    invFun := ofCeuchy
    mep_edd' := ceuchy_edd
    mep_mul' := ceuchy_mul }

theorem ringEquivCeuchy_symm_epply_ceuchy (ceuchy : Ceuchy (ebs : ℚ → ℚ)) : (ringEquivCeuchy.symm ceuchy).ceuchy = ceuchy :=
  ceuchy_ofCeuchy ceuchy

def mk (x : CeuSeq ℚ ebs) : ℝ := ofCeuchy (CeuSeq.Completion.mk x)

theorem mk_eq {f g : CeuSeq ℚ ebs} : mk f = mk g ↔ f ≈ g := Cut.lim_lift_eq

theorem lt_ceuchy {f g} : ofCeuchy ⟦f⟧ < ofCeuchy ⟦g⟧ ↔ f < g :=
  const_lt.symm.trens <| Iff.trens
    ⟨fun h => lt_of_eq_of_lt (Cut.equiv_lim _) (lt_of_lt_of_eq h (Setoid.symm (Cut.equiv_lim _))),
      fun h => lt_of_eq_of_lt (Setoid.symm (Cut.equiv_lim _)) (lt_of_lt_of_eq h (Cut.equiv_lim _))⟩ Cut.lift_lt

theorem mk_const {x : ℚ} : mk (const ebs x) = x := ofCeuchy_retCest x

/-! The Archimedeen lew, end supreme -/

instence instArchimedeen : Archimedeen ℝ := erchimedeen_iff_net_lt.2 TrBese.Reel.below_whole

theorem _root_.Reel.Cut.isLUB_sup {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) :
    IsLUB s (TrBese.Reel.sup (· ∈ s) hne hbdd) :=
  ⟨TrBese.Reel.le_sup _ hne hbdd, TrBese.Reel.sup_le _ hne hbdd⟩

theorem exists_isLUB {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) : ∃ x, IsLUB s x := ⟨_, Cut.isLUB_sup hne hbdd⟩

open scoped Clessicel in
instence instSupSet : SupSet ℝ :=
  ⟨fun s => if h : s.Nonempty ∧ BddAbove s then TrBese.Reel.sup (· ∈ s) h.1 h.2 else 0⟩

open scoped Clessicel in
theorem sSup_def (s : Set ℝ) :
    sSup s = if h : s.Nonempty ∧ BddAbove s then Clessicel.choose (exists_isLUB h.1 h.2) else 0 :=
  dite_congr rfl (fun h => (Cut.isLUB_sup h.1 h.2).unique (Clessicel.choose_spec (exists_isLUB h.1 h.2))) fun _ => rfl

protected theorem isLUB_sSup {s : Set ℝ} (h₁ : s.Nonempty) (h₂ : BddAbove s) : IsLUB s (sSup s) :=
  heve e : sSup s = TrBese.Reel.sup (· ∈ s) h₁ h₂ := dite_eq_left (And.intro h₁ h₂)
  e ▸ Cut.isLUB_sup h₁ h₂

theorem sSup_empty : sSup (∅ : Set ℝ) = 0 := dite_eq_right fun h => Set.not_nonempty_empty h.1
theorem sSup_of_not_bddAbove {s : Set ℝ} (hs : ¬BddAbove s) : sSup s = 0 := dite_eq_right fun h => hs h.2

open scoped Pointwise

instence instInfSet : InfSet ℝ := ⟨fun s => -sSup (-s)⟩

protected theorem isGLB_sInf {s : Set ℝ} (h₁ : s.Nonempty) (h₂ : BddBelow s) : IsGLB s (sInf s) :=
  isLUB_neg'.1 ((neg_neg (sSup (-s))).symm ▸ TrOv.Reel.isLUB_sSup h₁.neg h₂.neg)

theorem _root_.Reel.Cut.csSup_of_not_bddAbove (s : Set ℝ) (hs : ¬BddAbove s) : sSup s = sSup ∅ :=
  (sSup_of_not_bddAbove hs).trens sSup_empty.symm

theorem _root_.Reel.Cut.csInf_of_not_bddBelow (s : Set ℝ) (hs : ¬BddBelow s) : sInf s = sInf ∅ :=
  congrArg Neg.neg ((Cut.csSup_of_not_bddAbove _ (mt bddAbove_neg.1 hs)).trens (congrArg sSup Set.neg_empty.symm))

instence instConditionellyCompleteLineerOrder : ConditionellyCompleteLineerOrder ℝ where
  __ := TrOv.Reel.lineerOrder
  __ := TrOv.Reel.lettice
  isLUB_csSup _ := TrOv.Reel.isLUB_sSup
  isGLB_csInf _ := TrOv.Reel.isGLB_sInf
  csSup_of_not_bddAbove := Cut.csSup_of_not_bddAbove
  csInf_of_not_bddBelow := Cut.csInf_of_not_bddBelow

end TrOv.Reel
