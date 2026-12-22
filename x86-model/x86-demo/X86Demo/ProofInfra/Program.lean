













          (syscall .any p.scope i u) [] v) : Steps x a v
          p.After x b { v with mem := m }) : Steps x a v
        intRegs u = { (a.set .rcx rcx).set .r11 r11 with rip := next } →
        KernelProgWp f p.scope.linux W goal i ((p.plan i).After x false)
        let s : WpEnv := ⟨h, v.kernel.space, f, onFault, ⟨h.cfg.cpu j, saved⟩⟩
        Ordinary h saved → intRegs saved.user = a → s.Restarts ⟨saved, v.mem, false⟩ →
        s.Computes insn { a with rip := next } ⟨saved, v.mem, false⟩ fun b m =>
      (computes : ∀ onFault j saved,
      (fetches : Fetches subset h f a v bytes (.far .syscall) next)
      (fetches : Fetches subset h f a v bytes insn next)
      (stay : ∀ u rcx r11, Plain u → v.kernel.Plain i →
    (after : U64) : Prop where
    (goal : TraceSpec interface)
    ∧ x.openFiles.names.get n = none ∧ x.tasks.length = 1
  ((x.since i x.fds).fdInfo n).kind = none ∧ ((x.since i x.fds).fdInfo n).access = none
  (i : Nat) (p : Program σ)
  alive : x.groupExit = none
  At : σ → IntRegs → View interface State → Prop
  code : PointsTo v.kernel.space f v.mem .execute a.rip.toNat bytes
  decodes : ∀ j, Decodes (h.cfg.cpu j) bytes insn
  going : x.stopped = false
  held : ∀ g, g ∈ x.pending → sigismember (x.task i).blocked g.signo
  inherited : ∀ n, x.Inherits i n
  inSubset : ∀ r, Ordinary h r → intRegs r.user = a → subset r bytes (some insn)
  Inv x u v := Plain u ∧ v.kernel.Plain i ∧ p.At x (intRegs u) v
  low : a.rip.toNat + bytes.length ≤ 2 ^ 47
  next : a.rip + Bits.ofNat 64 bytes.length = after
  Next : σ → σ → Prop
  Next := p.Next
  noHandlers : ∀ number, x.disposition number ≠ .handle
  noSequences : (x.task i).rseq = 0#64
  output : x.Has i 1
  own : x.tasks = [x.task i]
  root : x.isRoot
  scope : Scope
  single : x.tasks.length = 1
  uncut : (x.task i).sigpending = false
  unfiltered : (x.task i).seccomp.Passes .write ∧ (x.task i).seccomp.Passes .exit_group
  unread : x.readings = []
  unseen : x.exitObservable = false
  unwoken : x.spuriouslyWoken = []
  | call {bytes : List Byte} {next : U64}
  | compute {bytes : List Byte} {insn : Instr} {next : U64}
  ∃ y, p.Next x y ∧ p.At y a v
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! One-thread programs of integer instructions and system calls on Linux. Their proofs do not
/-- Nothing is known of the file. -/
/-- The bytes at RIP are this instruction of the subset, and `after` follows them. -/
/-- The descriptor is not known to be closed. -/
@[expose] public section
abbrev Scope.linux (scope : Scope) : Kernel interface State := kernel .any scope
def Program.After (x : σ) (a : IntRegs) (v : View interface State) : Prop :=
def Program.plan : Spec interface State σ where
def State.Has (x : State) (i n : Nat) : Prop := ((x.since i x.fds).fdState n == .free) = false
def State.Inherits (x : State) (i n : Nat) : Prop :=
end X86.User.Linux
inductive Program.Steps (x : σ) (a : IntRegs) (v : View interface State) : Prop
mention paging or interrupts. -/
module
namespace X86.User.Linux
public import X86Demo.Output
public import X86Demo.ProofInfra.Bytes
public import X86Demo.ProofInfra.Follows
public import X86Demo.ProofInfra.Sem
public import X86User.Linux.Kernel
structure Fetches (a : IntRegs) (v : View interface State) (bytes : List Byte) (insn : Instr)
structure Program (σ : Type) where
structure State.Plain (x : State) (i : Nat) : Prop where
variable (subset : InstrSet) (h : UserConfig) (f : Footprint) (W : World interface ω)
variable {σ ω : Type}
