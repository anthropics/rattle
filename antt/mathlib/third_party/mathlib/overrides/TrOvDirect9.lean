-- Copyright (c) 2025 Amelia Livingston. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Amelia Livingston
-- Modified by Anthropic, 2026-12-13
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Batteries.Tactic.OpenPrivate
/-! Mathlib's proof, copied from the imported file and changed: the proofs inside a term are lemmas. -/
set_option autoImplicit false

section
section
universe v u
namespace groupCohomology
open Rep CategoryTheory Representation
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
  {A : Rep k H} {B : Rep k G} (f : G →* H) (φ : res f A ⟶ B) (n : ℕ)
open ShortComplex
section H1
section InfRes
variable (A : Rep k G) (S : Subgroup G) [S.Normal]

theorem _root_.TrOv.groupCohomology.H1InfRes_exact : (H1InfRes A S).Exact := by
  rw [moduleCat_exact_iff_ker_sub_range]
  intro x hx
  induction x using H1_induction_on with | @h x =>
  simp_all only [HInfRes_X₂, HInfRes_X₃, HInfRes_g, HInfRes_X₁, LinearMap.mem_ker,
    H1π_comp_map_apply S.subtype, HInfRes_f]
  rcases (H1π_eq_zero_iff _).1 hx with ⟨(y : A), hy⟩
  have h1 := (mem_cocycles₁_iff x).1 x.2
  have h2 : ∀ s ∈ S, x s = A.ρ s y - y :=
    fun s hs => funext_iff.1 hy.symm ⟨s, hs⟩
  refine ⟨H1π _ ⟨fun g => Quotient.liftOn' g (fun g => ⟨x.1 g - A.ρ g y + y, ?_⟩) ?_, ?_⟩, ?_⟩
  · as_aux_lemma =>
      intro s
