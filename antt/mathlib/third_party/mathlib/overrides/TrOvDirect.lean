


    equation% FirstOrder.Language.BoundedFormula.toPrenexImp.match_1 3 := by
    equation% FirstOrder.Language.BoundedFormula.toPrenexImpRight.match_1 3 := by
    first | rfl | exact (n₂ _ rfl).elim | cases d <;> first | rfl | cases b <;> first | rfl | exact (n₁ _ rfl).elim
    first | rfl | exact (n₂ _ rfl).elim | cases d <;> first | rfl | cases b <;> first | rfl | exact (n₁ _ rfl).elim
  cases p
  intro L α motive x φ ψ h₁ h₂ h₃ n₁ n₂
  intro L α motive x φ ψ h₁ h₂ h₃ n₁ n₂
  intro V G u motive v p h₁ h₂ h₃ h
  rcases φ with _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | ⟨c, d⟩ | _, b⟩ | _ <;>
  rcases ψ with _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | ⟨c, d⟩ | _, b⟩ | _ <;>
  return (← getConstInfo (← Match.getEquationsFor (← realizeGlobalConstNoOverloadWithInfo m)).eqnNames[k.getNat - 1]!).type
  · exact (h rfl HEq.rfl).elim
  · rfl
-- Authors: Aaron Anderson
-- Authors: Kyle Miller, Pim Otte, Daniel Weber, Rida Hamadani
-- Copyright (c) 2021 Aaron Anderson. All rights reserved.
-- Copyright (c) 2021 Kyle Miller. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! The last equations of three matchers, by cases alone: Lean's proofs repeat the bodies, which src/decast.rs changes. -/
elab "equation% " m:ident k:num : term => do
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.ModelTheory.Complexity
open Lean Meta Elab Term in
theorem TrOv.FirstOrder.Language.BoundedFormula.toPrenexImp.match_1.eq_3.{u_1, u_2, u_3, u_4} :
theorem TrOv.FirstOrder.Language.BoundedFormula.toPrenexImpRight.match_1.eq_3.{u_1, u_2, u_3, u_4} :
theorem TrOv.SimpleGraph.Walk.drop.match_1.eq_2.{u_1, u_2} : equation% SimpleGraph.Walk.drop.match_1 2 := by
