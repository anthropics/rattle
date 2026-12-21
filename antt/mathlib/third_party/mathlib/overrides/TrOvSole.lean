-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Leonardo de Moura, Mario Carneiro
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Kevin Buzzard, Yury Kudryashov, Frédéric Dupuis,
--   Heather Macbeth
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Kyle Miller
-- Copyright (c) 2017 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro
-- Copyright (c) 2017 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Tim Baumann, Stephen Morgan, Kim Morrison, Floris van Doorn
-- Copyright (c) 2021 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johan Commelin, Kim Morrison
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Robert Y. Lewis
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Benjamin Davidson
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Kevin Kappelmann
-- Copyright (c) 2022 Joseph Myers. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Joseph Myers
-- Copyright (c) 2018 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Joey van Langen, Casper Putz
-- Copyright (c) 2024 Yury Kudryashov. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yury Kudryashov
-- Copyright (c) 2018 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Sébastien Gouëzel
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker, Johan Commelin
-- Copyright (c) 2020 Johan Commelin. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johan Commelin
-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro
-- Copyright (c) 2019 Reid Barton. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Patrick Massot, Sébastien Gouëzel, Zhouhang Zhou, Reid Barton
-- Copyright (c) 2025 Joël Riou. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Joël Riou
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Chris Hughes, Joey van Langen, Casper Putz
-- Copyright (c) 2020 Chris Hughes. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Chris Hughes
-- Copyright (c) 2023 María Inés de Frutos-Fernández. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: María Inés de Frutos-Fernández
-- Copyright (c) 2025 Thomas Browning. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Thomas Browning
-- Copyright (c) 2018 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Chris Hughes, Anne Baanen
-- Copyright (c) 2023 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Sébastien Gouëzel
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Floris van Doorn
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Floris van Doorn
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Floris van Doorn, Violeta Hernández Palacios
-- Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Violeta Hernández Palacios
-- Modified by Anthropic, 2026-12-13
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.RingTheory.IsGaloisGroup.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.SetTheory.Cardinal.ENat
/-! Definitions that choose what is unique, changed from Mathlib's to do so with no choice. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base defines or proves. -/
set_option autoImplicit false
set_option warn.classDefReducibility false
set_option linter.overlappingInstances false
universe u

axiom TrBase.sole {α : Sort u} (h : Nonempty α) (one : ∀ a b : α, a = b) : α
axiom TrBase.the {α : Sort u} (p : α → Prop) (h : ∃ x, p x) (one : ∀ a b, p a → p b → a = b) : α
axiom TrBase.the_spec {α : Sort u} (p : α → Prop) (h : ∃ x, p x) (one : ∀ a b, p a → p b → a = b) : p (TrBase.the p h one)

open Lean Elab Term in
/-- The type of a constant, over the overrides that stand so far. -/
elab "anew% " x:ident : term => do
  let env ← getEnv
  let t := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)).type
  return t.replace fun | .const n ls => if env.contains (`TrOv ++ n) && !n.isInternalDetail then some (.const (`TrOv ++ n) ls) else none | _ => none

open Lean Elab Command in
/-- `again X := v` declares `TrOv.X`, with the levels and the type of `X`. -/
elab "again " x:ident " := " v:term : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverload x
  let i ← getConstInfo c
  -- the name of an equation is reserved
  let n := match c with | .str (.str p a) b => if b == "eq_1" || b == "eq_def" then .str p s!"{a}.{b}" else c | _ => c
  let (n, us) := (mkIdent (`TrOv ++ n), (i.levelParams.map mkIdent).toArray)
  let d ← if us.isEmpty then `(Parser.Command.declId| $n:ident) else `(Parser.Command.declId| $n:ident.{$us,*})
  withScope (fun s => { s with levelNames := [] }) do
    if i matches .thmInfo _ then elabCommand (← `(theorem $d : anew% $(mkCIdent c) := $v))
    else elabCommand (← `(noncomputable def $d : anew% $(mkCIdent c) := $v))

open Lean Meta Elab Term in
/-- A proof that the inverse of `Equiv.ofBijective` is `surjInv`, where `@[simps]` had unfolded it. -/
elab "inverse% " x:ident : term => do
  forallTelescope (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)).type fun xs t => do
    let r := t.appArg!
    let some s := r.find? (·.isAppOfArity ``Function.Bijective.surjective 4) | throwError "no bijection"
    let (f, hf, b) := (s.appFn!.appArg!, s.appArg!, r.appArg!)
    let e ← mkAppM ``Equiv.apply_symm_apply #[← mkAppM ``Equiv.ofBijective #[f, hf], b]
    let k ← mkEqSymm (← mkAppM ``Function.surjInv_eq #[s, b])
    mkLambdaFVars xs (← mkAppOptM' (← mkAppM ``Function.Bijective.injective #[hf]) #[t.appFn!.appArg!, r, ← mkEqTrans e k])

open Lean Meta Elab Term in
/-- Lean's proof, with `Equiv.ofBijective` folded again. -/
elab "folded% " x:ident : term => do
  let v := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)).value! (allowOpaque := true)
  let part (field : Name) (s : Expr) := mkApp3 (.const field s.getAppFn.constLevels!) (s.getArg! 0) (s.getArg! 1)
    (mkAppN (.const ``Equiv.ofBijective s.getAppFn.constLevels!) s.getAppArgs)
  return v.replace fun e =>
    if e.isAppOfArity ``Function.surjInv 4 && e.appArg!.isAppOfArity ``Function.Bijective.surjective 4 then
      some (part ``Equiv.invFun e.appArg!)
    else if e.isAppOfArity ``Function.leftInverse_surjInv 4 then some (part ``Equiv.left_inv e)
    else if e.isAppOfArity `Equiv.ofBijective._proof_1 4 then some (part ``Equiv.right_inv e)
    else none

open TrBase Function

again Equiv.ofBijective := fun f hf =>
  { toFun := f
    invFun := fun b => the (fun a => f a = b) (hf.2 b) fun _ _ h k => hf.1 (h.trans k.symm)
    left_inv := fun a => hf.1 (the_spec (fun x => f x = f a) _ _)
    right_inv := fun b => the_spec (fun a => f a = b) _ _ }

again Equiv.ofInjective := fun f hf =>
  { toFun := fun a => ⟨f a, a, rfl⟩
    invFun := fun b => the (fun a => f a = b.1) b.2 fun _ _ h k => hf (h.trans k.symm)
    left_inv := fun a => hf (the_spec (fun x => f x = f a) _ _)
    right_inv := fun b => Subtype.ext (the_spec (fun a => f a = b.1) _ _) }

again LinearEquiv.ofInjective := fun f _ _ h =>
  { LinearMap.rangeRestrict f with
    toFun := LinearMap.rangeRestrict f
    invFun := fun y => the (fun x => f x = y.1) y.2 fun _ _ e k => h (e.trans k.symm)
    left_inv := fun x => h (the_spec (fun z => f z = f x) _ _)
    right_inv := fun y => Subtype.ext (the_spec (fun x => f x = y.1) _ _) }

again Set.Finite.fintype := fun h => sole h.nonempty_fintype fun a b => Subsingleton.elim a b
again Fintype.ofFinite := fun α _ => sole (nonempty_fintype α) fun a b => Subsingleton.elim a b

section
open CategoryTheory
again CategoryTheory.inv := fun {_} _ {X Y} f I =>
  the (fun g : Y ⟶ X => f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) I.1 fun g g' h k =>
    (Category.comp_id g).symm.trans <| (congrArg (g ≫ ·) k.1.symm).trans <| (Category.assoc g f g').symm.trans <|
      (congrArg (· ≫ g') h.2).trans (Category.id_comp g')
again CategoryTheory.IsIso.hom_inv_id := fun {_} _ {X Y} f I => (the_spec (fun g : Y ⟶ X => f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) I.1 _).1
again CategoryTheory.IsIso.inv_hom_id := fun {_} _ {X Y} f I => (the_spec (fun g : Y ⟶ X => f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) I.1 _).2
end

section
open scoped Classical
again ComplexShape.next := fun c i => if h : ∃ j, c.Rel i j then the (fun j => c.Rel i j) h fun _ _ => c.next_eq else i
again ComplexShape.prev := fun c i => if h : ∃ j, c.Rel j i then the (fun j => c.Rel j i) h fun _ _ => c.prev_eq else i
again ComplexShape.next_eq' := fun c i j h => (dite_eq_left ⟨j, h⟩).trans (c.next_eq (the_spec (fun j => c.Rel i j) _ _) h)
again ComplexShape.prev_eq' := fun c i j h => (dite_eq_left ⟨j, h⟩).trans (c.prev_eq (the_spec (fun j => c.Rel j i) _ _) h)
end

again CauSeq.lim := fun {_} _ _ _ {_} _ {abv} _ _ s =>
  the (fun b => s ≈ CauSeq.const abv b) (CauSeq.complete s) fun _ _ h k =>
    CauSeq.const_equiv.1 (Setoid.trans (Setoid.symm h) k)
again CauSeq.equiv_lim := fun {_} _ _ _ {_} _ {abv} _ _ s => the_spec (fun b => s ≈ CauSeq.const abv b) _ _

theorem Real.cos_lt_cos_of_mem_Icc_one_two {x y : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) (hy : y ∈ Set.Icc (1 : ℝ) 2) (h : y < x) :
    cos x < cos y := by
  have a : 0 < sin ((x + y) / 2) := sin_pos_of_pos_of_le_two (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])
  have b : 0 < sin ((x - y) / 2) := sin_pos_of_pos_of_le_two (by linarith) (by linarith [hx.2, hy.1])
  rw [← sub_neg, cos_sub_cos]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos two_pos) a) b

theorem Real.cos_eq_zero_unique (x y : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2 ∧ cos x = 0) (hy : y ∈ Set.Icc (1 : ℝ) 2 ∧ cos y = 0) :
    x = y :=
  le_antisymm (le_of_not_gt fun h => (cos_lt_cos_of_mem_Icc_one_two hx.1 hy.1 h).ne (hx.2.trans hy.2.symm))
    (le_of_not_gt fun h => (cos_lt_cos_of_mem_Icc_one_two hy.1 hx.1 h).ne (hy.2.trans hx.2.symm))

again Real.pi := 2 * the (fun x => x ∈ Set.Icc (1 : ℝ) 2 ∧ Real.cos x = 0) Real.exists_cos_eq_zero Real.cos_eq_zero_unique
theorem Real.pi_div_two_spec : TrOv.Real.pi / 2 ∈ Set.Icc (1 : ℝ) 2 ∧ cos (TrOv.Real.pi / 2) = 0 :=
  (mul_div_cancel_left₀ _ two_ne_zero : TrOv.Real.pi / 2 = _).symm ▸ the_spec _ exists_cos_eq_zero cos_eq_zero_unique
again Real.cos_pi_div_two := Real.pi_div_two_spec.2
again Real.one_le_pi_div_two := Real.pi_div_two_spec.1.1
again Real.pi_div_two_le_two := Real.pi_div_two_spec.1.2

theorem exists_floor_of_bounded {α : Type u} [Ring α] [LinearOrder α] [IsOrderedRing α] [Nontrivial α]
    (bounded : ∀ x : α, ∃ n : ℕ, x ≤ n) (x : α) : ∃ fl : ℤ, ∀ z : ℤ, z ≤ fl ↔ (z : α) ≤ x :=
  exists_floor' x
    ((bounded (-x)).elim fun n hn => ⟨-n, by rw [Int.cast_neg, Int.cast_natCast]; exact neg_le.1 hn⟩)
    ((bounded x).elim fun n hn => ⟨n, (Int.cast_natCast n : ((n : ℤ) : α) = n).symm ▸ hn⟩)

again FloorRing.ofBounded := fun α _ _ _ _ bounded =>
  .ofFloor α
