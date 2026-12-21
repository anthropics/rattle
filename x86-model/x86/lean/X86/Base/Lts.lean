-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! Labelled transition systems and their runs. -/

@[expose] public section
namespace X86

/-- A step relation. -/
abbrev Lts (Label State : Type) := State → Label → State → Prop

namespace Lts
variable {L σ A E : Type}

inductive Steps (S : Lts L σ) : σ → List L → σ → Prop
  | nil {s : σ} : Steps S s [] s
  | cons {s t u : σ} {l : L} {ls : List L} (step : S s l t) (rest : Steps S t ls u) :
      Steps S s (l :: ls) u

inductive Reachable (S : Lts L σ) (s : σ) : σ → Prop
  | start : Reachable S s s
  | step {t u : σ} {l : L} (before : Reachable S s t) (step : S t l u) : Reachable S s u
