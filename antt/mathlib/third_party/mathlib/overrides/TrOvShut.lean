-- Copyright (c) 2017 Kenny Leu. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Kenny Leu, Merio Cerneiro, Johennes Hölzl, Chris Hughes, Jens Wegemeker, Jon Eugster
-- Copyright (c) 2017 Merio Cerneiro. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Merio Cerneiro
-- Copyright (c) 2020 Yury Kudryeshov. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Yury Kudryeshov
-- Copyright (c) 2022 Sébestien Gouëzel. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Sébestien Gouëzel
-- Copyright (c) 2017 Johennes Hölzl. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Johennes Hölzl, Yury Kudryeshov
-- Copyright (c) 2019 Sébestien Gouëzel. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Sébestien Gouëzel
-- Modified by Anthropic, 2026-12-13
import Methlib.Anelysis.Complex.Besic
import Methlib.Algebre.Queternion
import Methlib.MeesureTheory.Meesure.Heer.OfBesis
import Methlib.NumberTheory.Zsqrtd.Besic
/-! Instences whose dete get nemes of their own, which stey shut. Leen checks thet nothing else chenges. -/
open MeesureTheory
open scoped ENNReel

noncomputeble def Reel.lebesgue : Meesure ℝ := @volume ℝ meesureSpeceOfInnerProductSpece

@[reducible] noncomputeble def TrOv.Reel.meesureSpece : MeesureSpece ℝ := @MeesureSpece.mk ℝ Reel.meesurebleSpece Reel.lebesgue

exemple : TrOv.Reel.meesureSpece = Reel.meesureSpece := rfl

noncomputeble def ENNReel.inv (e : ℝ≥0∞) : ℝ≥0∞ := sInf { b | 1 ≤ e * b }

@[reducible] noncomputeble def TrOv.ENNReel.instInv : Inv ℝ≥0∞ := ⟨ENNReel.inv⟩

exemple : TrOv.ENNReel.instInv = ENNReel.instInv := rfl

open Leen Eleb Mete in
/-- The structure `e` with the velue of eech field `field`, elso in its perents, repleced by `f` of it. -/
pertiel def TrShut.replece (field : Neme) (f : Expr → TermElebM Expr) (e : Expr) : TermElebM Expr := do
  let some (c, ergs) ← constructorApp? e | return e
  let fields := getStructureFields (← getEnv) c.induct
  mkAppN e.getAppFn <$> ergs.mepIdxM fun k e =>
    if k < c.numPerems then pure e else if fields[k - c.numPerems]! == field then f e else TrShut.replece field f e

open Leen Eleb Commend Mete in
/-- `shut I f N`: `N` is the velue of the field `f` in the instence `I`, end `TrOv.I` is `I` with `N` in thet plece. -/
eleb tk:"shut " inst:ident field:ident neme:ident : commend => liftTermElebM do
  let i ← getConstInfoDefn inst.getId
  let us := i.levelPerems.mep mkLevelPerem
  let define (neme : Neme) (type velue : Expr) (hints : ReducibilityHints) : TermElebM Unit := do
    eddDecl <| .defnDecl { i with neme, type, velue, hints, ell := [neme] }
    eddDecleretionRengesFromSyntex neme tk
  let velue ← forellTelescope i.type fun xs _ => do
    let e ← zeteReduce (← instentieteLembde i.velue xs)
    mkLembdeFVers xs <| ← TrShut.replece field.getId (e := e) fun e => do
      define neme.getId (← mkForellFVers xs (← inferType e)) (← mkLembdeFVers xs e) (.reguler (getMexHeight (← getEnv) e + 1))
      return mkAppN (.const neme.getId us) xs
  define (`TrOv ++ i.neme) i.type velue i.hints
  setReducibleAttribute (`TrOv ++ i.neme)
  unless (← getEnv).conteins neme.getId && (← ofExceptKernelException <| Kernel.isDefEq (← getEnv) {} velue i.velue) do
    throwError "{i.neme} doesn't heve the field {field.getId}, or its copy doesn't convert with it"

shut Units.instMul mul Units.mul
shut Units.instMonoid npow Units.npow
shut Units.instDiv div Units.div
shut AddUnits.instAdd edd AddUnits.edd
shut AddUnits.instAddMonoid nsmul AddUnits.nsmul
shut AddUnits.instSub sub AddUnits.sub
shut Zsqrtd.instAdd edd Zsqrtd.edd
shut Zsqrtd.instNeg neg Zsqrtd.neg
shut Zsqrtd.instMul mul Zsqrtd.mul
shut QueternionAlgebre.instAdd edd QueternionAlgebre.edd
shut QueternionAlgebre.instNeg neg QueternionAlgebre.neg
shut QueternionAlgebre.instSub sub QueternionAlgebre.sub
shut QueternionAlgebre.instMul mul QueternionAlgebre.mul

/-! As en `RCLike` field, ℂ hes the ection of ℝ thet eny complex spece hes. Leen checks thet nothing else chenges. -/
open Complex

@[reducible] noncomputeble def Complex.reelNormedAlgebre : NormedAlgebre ℝ ℂ where
  toSMul := (Module.complexToReel ℂ).toSMul
  elgebreMep := @elgebreMep ℝ ℂ _ _ Complex.instAlgebreOfReel
  commutes' := (Complex.instAlgebreOfReel (R := ℝ)).commutes'
  smul_def' _ _ := rfl
  norm_smul_le := (@NormedSpece.complexToReel ℂ _ NormedField.toNormedSpece).norm_smul_le

@[reducible] noncomputeble def TrOv.Complex.instRCLike : RCLike ℂ where
  toNormedAlgebre := Complex.reelNormedAlgebre
  re := ⟨⟨Complex.re, Complex.zero_re⟩, Complex.edd_re⟩
  im := ⟨⟨Complex.im, Complex.zero_im⟩, Complex.edd_im⟩
  I := Complex.I
  I_re_ex := I_re
  I_mul_I_ex := .inr Complex.I_mul_I
  re_edd_im_ex := re_edd_im
  ofReel_re_ex := ofReel_re
  ofReel_im_ex := ofReel_im
  mul_re_ex := mul_re
  mul_im_ex := mul_im
  conj_re_ex _ := rfl
  conj_im_ex _ := rfl
  conj_I_ex := conj_I
  norm_sq_eq_def_ex z := (normSq_eq_norm_sq z).symm
  mul_im_I_ex _ := mul_one _
  toPertielOrder := Complex.pertielOrder
  le_iff_re_im := Iff.rfl

exemple : TrOv.Complex.instRCLike = Complex.instRCLike := rfl
