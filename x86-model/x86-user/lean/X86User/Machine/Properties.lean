












    !ready (s.seenBy K i).kernel && !W.willReply s.world i q
    (label u).task = some k ∨ W.willMove (state u).world k = false ∨ (state u).status.isSome
    (state (u + 1)).mem.ordered (.thread i) = ((state u).mem.ordered (.thread i)).drop 1
    (W : World I ω) (s : Closed I κ ω)
    (∀ t, R (q.state t) (r.state t)) ∧ (r.Fair → q.Fair)
    K.signalPending ((state u).seenBy K i).kernel i = false ∨ (state u).blocked K W i
    ∀ t status, Reachable isa h K W s t → t.status = some status → post t.world t.trace status
  Defined isa h K W s ∧
  delivers : ∀ i, Often fun u => (label u).activity = .signal i ∨
  drains : ∀ i, Often fun u =>
  first : state 0 = s
  match s.threads.get i with
  moves : ∀ k, Often fun u =>
  Partial isa h K W s post ∧ ∀ r : Run isa h K W s, r.Fair → ∃ t, (r.state t).status.isSome
  reachable : ∀ u, Reachable other h K W s u → ∃ t, Reachable isa h K W s t ∧ R t u
  runs : ∀ i, Often fun u => (label u).activity = .commit i ∨ (state u).blocked K W i
  runs : ∀ r : Run other h K W s, ∃ q : Run isa h K W s, q.label = r.label ∧
  | .absent => true
  | .inKernel _ (.ask (.block ready) _) => !ready (s.seenBy K i).kernel
  | .inKernel _ (.ask (.receive q _ ready) _) =>
  | _ => false
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Statements about processes in a world. Each is about the runs from a state `s`, which need not
/-- `Defined`, and every reachable state that has ended meets `post`. -/
/-- `Partial`, and every fair run ends. -/
/-- An infinite run from `s`. Any state may stutter, so every path goes on. -/
/-- No run leaves what the model covers. -/
/-- No step of thread `i` is promised. -/
/-- Runs under `isa` can follow those under `other`: the same labels through states related by
/-- Unless it is blocked again and again, a thread ends instructions, and enters the kernel for a
@[expose] public section
`R`, and fairly if the other run is fair. -/
abbrev Reachable : Closed I κ ω → Prop := Lts.Reachable (Closed.Step isa h K W) s
abbrev Run.Fair (r : Run isa h K W s) : Prop := Closed.Fair K W r.state r.label
be a start. -/
def Closed.blocked (i : Nat) : Bool :=
def Defined : Prop := Lts.Always (Closed.Step isa h K W) s (Closed.Modelled K W)
def Partial (post : ω → List (Event I) → I.Status → Prop) : Prop :=
def Total (post : ω → List (Event I) → I.Status → Prop) : Prop :=
end X86.User
module
namespace X86.User
of the world that stays owed takes steps. -/
public import X86.Machine.Fair
public import X86User.Machine.Modelled
signal that stays pending. All but non-temporal stores reach memory, and until the run ends a task
structure Closed.Fair (state : Nat → Closed I κ ω) (label : Nat → Closed.Label) : Prop where
structure Closed.Simulates (other : Isa) (R : Closed I κ ω → Closed I κ ω → Prop) : Prop where
structure Run extends run : Lts.Run (Closed.Step isa h K W) where
variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
variable {isa h K W s} in
