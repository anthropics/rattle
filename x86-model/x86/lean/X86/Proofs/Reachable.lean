








  (start.step x).trans rest
  induction h with
  induction h with
  induction h with
  induction second with
  | cons x _ ih => exact .head x ih
  | cons y _ ih => exact .cons y (ih x)
  | nil => exact .cons x .nil
  | nil => exact .start
  | start => exact first
  | start => exact ⟨_, .nil⟩
  | step _ x ih => exact .step ih x
  | step _ x ih => exact ih.elim fun _ y => ⟨_, y.snoc x⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Facts about finite runs. -/
@[expose] public section
end X86.Lts
module
namespace X86.Lts
public import X86.Base.Lts
theorem Reachable.head {l} (x : S s l t) (rest : S.Reachable t u) : S.Reachable s u :=
theorem Reachable.steps (h : S.Reachable s t) : ∃ ls, S.Steps s ls t := by
theorem Reachable.trans (first : S.Reachable s t) (second : S.Reachable t u) : S.Reachable s u := by
theorem Steps.reaches {ls} (h : S.Steps s ls t) : S.Reachable s t := by
theorem Steps.snoc {ls l} (h : S.Steps s ls t) (x : S t l u) : S.Steps s (ls ++ [l]) u := by
variable {L σ : Type} {S : Lts L σ} {s t u : σ}
