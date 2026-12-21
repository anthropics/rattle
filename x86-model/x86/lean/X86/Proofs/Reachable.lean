-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Lts

/-! Facts about finite runs. -/

@[expose] public section
namespace X86.Lts
variable {L σ : Type} {S : Lts L σ} {s t u : σ}

theorem Reachable.trans (first : S.Reachable s t) (second : S.Reachable t u) : S.Reachable s u := by
  induction second with
  | start => exact first
  | step _ x ih => exact .step ih x

theorem Reachable.head {l} (x : S s l t) (rest : S.Reachable t u) : S.Reachable s u :=
