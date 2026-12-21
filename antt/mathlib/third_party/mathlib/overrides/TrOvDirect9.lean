



            h2 (g⁻¹ * s * g) (Subgroup.Normal.conj_mem' ‹_› _ s.2 _)]
            Representation.self_inv_apply]
          abel
          simp [add_eq_of_eq_sub (h2 s s.2), sub_eq_of_eq_add (h1 s g)]
          simp [eq_sub_of_add_eq' (h1 g (g⁻¹ * s * g)).symm,
          simp only [mul_assoc, mul_inv_cancel_left, map_mul, Module.End.mul_apply, map_sub,
        _ = x (g * (g⁻¹ * s * g)) - A.ρ g (A.ρ (g⁻¹ * s * g) y - y) - A.ρ g y + y := by
        _ = x (s * g) - x s - A.ρ s (A.ρ g y) + (x s + y) := by
        _ = x g - A.ρ g y + y := by
      apply Subtype.ext
      calc
      cocycles₁.coe_mk (A := A.quotientToInvariants S), ← sub_sub]
      have := congr(A.ρ g $(h2 (g⁻¹ * h) <| QuotientGroup.leftRel_apply.1 hgh))
      induction g using QuotientGroup.induction_on with | @H g =>
      induction h using QuotientGroup.induction_on with | @H h =>
      intro g h
      intro g h hgh
      intro s
      rw [mem_cocycles₁_iff]
      simp [← QuotientGroup.mk_mul, h1 g h, sub_add_eq_add_sub, add_assoc]
      simp_all [← sub_eq_add_neg, sub_eq_sub_iff_sub_eq_sub]
    ext g
    fun s hs => funext_iff.1 hy.symm ⟨s, hs⟩
    H1π_comp_map_apply S.subtype, HInfRes_f]
    simp [coe_mapCocycles₁ (QuotientGroup.mk' S),
    simp only [H1π_comp_map_apply, H1π_eq_iff (A := A)]
    use y
  have h1 := (mem_cocycles₁_iff x).1 x.2
  have h2 : ∀ s ∈ S, x s = A.ρ s y - y :=
  induction x using H1_induction_on with | @h x =>
  intro x hx
  rcases (H1π_eq_zero_iff _).1 hx with ⟨(y : A), hy⟩
  refine ⟨H1π _ ⟨fun g => Quotient.liftOn' g (fun g => ⟨x.1 g - A.ρ g y + y, ?_⟩) ?_, ?_⟩, ?_⟩
  rw [moduleCat_exact_iff_ker_sub_range]
  simp_all only [HInfRes_X₂, HInfRes_X₃, HInfRes_g, HInfRes_X₁, LinearMap.mem_ker,
  {A : Rep k H} {B : Rep k G} (f : G →* H) (φ : res f A ⟶ B) (n : ℕ)
  · as_aux_lemma =>
  · as_aux_lemma =>
  · as_aux_lemma =>
  · symm
-- Authors: Amelia Livingston
-- Copyright (c) 2025 Amelia Livingston. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Mathlib's proof, copied from the imported file and changed: the proofs inside a term are lemmas. -/
end
end
end groupCohomology
end H1
end InfRes
import Batteries.Tactic.OpenPrivate
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
namespace groupCohomology
open Rep CategoryTheory Representation
open ShortComplex
section
section
section H1
section InfRes
set_option autoImplicit false
theorem _root_.TrOv.groupCohomology.H1InfRes_exact : (H1InfRes A S).Exact := by
universe v u
variable (A : Rep k G) (S : Subgroup G) [S.Normal]
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
