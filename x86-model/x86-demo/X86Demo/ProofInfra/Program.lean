-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Kernel
public import X86Demo.Output
public import X86Demo.ProofInfra.Bytes
public import X86Demo.ProofInfra.Follows
public import X86Demo.ProofInfra.Sem

/-! One-thread programs of integer instructions and system calls on Linux. Their proofs do not
mention paging or interrupts. -/

@[expose] public section
namespace X86.User.Linux
variable {σ ω : Type}

abbrev Scope.linux (scope : Scope) : Kernel interface State := kernel .any scope

structure Program (σ : Type) where
  scope : Scope
  At : σ → IntRegs → View interface State → Prop
  Next : σ → σ → Prop

/-- Nothing is known of the file. -/
def State.Inherits (x : State) (i n : Nat) : Prop :=
  ((x.since i x.fds).fdInfo n).kind = none ∧ ((x.since i x.fds).fdInfo n).access = none
    ∧ x.openFiles.names.get n = none ∧ x.tasks.length = 1

/-- The descriptor is not known to be closed. -/
def State.Has (x : State) (i n : Nat) : Prop := ((x.since i x.fds).fdState n == .free) = false

structure State.Plain (x : State) (i : Nat) : Prop where
  single : x.tasks.length = 1
  alive : x.groupExit = none
  going : x.stopped = false
  unseen : x.exitObservable = false
  noSequences : (x.task i).rseq = 0#64
  noHandlers : ∀ number, x.disposition number ≠ .handle
  held : ∀ g, g ∈ x.pending → sigismember (x.task i).blocked g.signo
  own : x.tasks = [x.task i]
  uncut : (x.task i).sigpending = false
  unwoken : x.spuriouslyWoken = []
