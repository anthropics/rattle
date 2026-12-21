










      (step : S s (i, none) t) (rest : Trace S t h u) : Trace S s h u
      (step : S s (i, some e) t) (rest : Trace S t h u) : Trace S s ((i, e) :: h) u
      Steps S s (l :: ls) u
  label : Nat → L
  state : Nat → σ
  step : ∀ t, S (state t) (label t) (state (t + 1))
  | cons {s t u : σ} {l : L} {ls : List L} (step : S s l t) (rest : Steps S t ls u) :
  | event {s t u : σ} {i : A} {e : E} {h : List (A × E)}
  | nil {s : σ} : Steps S s [] s
  | nil {s : σ} : Trace S s [] s
  | silent {s t u : σ} {i : A} {h : List (A × E)}
  | start : Reachable S s s
  | step {t u : σ} {l : L} (before : Reachable S s t) (step : S t l u) : Reachable S s u
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Labelled transition systems and their runs. -/
/-- A step relation. -/
/-- An infinite run. -/
/-- Every state reached from `s` satisfies `P`. -/
/-- Every step of `S` is a step of `T`. -/
/-- The events of a finite run, where each step has an agent and shows an event or is silent. -/
@[expose] public section
abbrev Lts (Label State : Type) := State → Label → State → Prop
def Always (S : Lts L σ) (s : σ) (P : σ → Prop) : Prop := ∀ t, S.Reachable s t → P t
def Le (S T : Lts L σ) : Prop := ∀ s l t, S s l t → T s l t
end Lts
end X86
inductive Reachable (S : Lts L σ) (s : σ) : σ → Prop
inductive Steps (S : Lts L σ) : σ → List L → σ → Prop
inductive Trace (S : Lts (A × Option E) σ) : σ → List (A × E) → σ → Prop
module
namespace Lts
namespace X86
structure Run (S : Lts L σ) where
variable {L σ A E : Type}
