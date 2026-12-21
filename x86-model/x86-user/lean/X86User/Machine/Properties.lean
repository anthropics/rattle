-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Fair
public import X86User.Machine.Modelled

/-! Statements about processes in a world. Each is about the runs from a state `s`, which need not
be a start. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (W : World I ω) (s : Closed I κ ω)

/-- No step of thread `i` is promised. -/
def Closed.blocked (i : Nat) : Bool :=
  match s.threads.get i with
  | .absent => true
  | .inKernel _ (.ask (.block ready) _) => !ready (s.seenBy K i).kernel
  | .inKernel _ (.ask (.receive q _ ready) _) =>
    !ready (s.seenBy K i).kernel && !W.willReply s.world i q
  | _ => false

/-- Unless it is blocked again and again, a thread ends instructions, and enters the kernel for a
signal that stays pending. All but non-temporal stores reach memory, and until the run ends a task
of the world that stays owed takes steps. -/
structure Closed.Fair (state : Nat → Closed I κ ω) (label : Nat → Closed.Label) : Prop where
  runs : ∀ i, Often fun u => (label u).activity = .commit i ∨ (state u).blocked K W i
  drains : ∀ i, Often fun u =>
    (state (u + 1)).mem.ordered (.thread i) = ((state u).mem.ordered (.thread i)).drop 1
  moves : ∀ k, Often fun u =>
    (label u).task = some k ∨ W.willMove (state u).world k = false ∨ (state u).status.isSome
