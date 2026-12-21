-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Bpf
public import X86User.Linux.Return

/-! Filters that a process puts on its own calls, and what happens in place of a refused call. -/

@[expose] public section
namespace X86.User.Linux

/-! ## Running a filter -/

/-- The input of a filter, by offset: the number of the call, the architecture, the address of the
call, which the model does not know, and the arguments. -/
def seccompData (number : Nat) (args : List U64) (offset : Nat) : Option (Bits 32) :=
  if offset == 0 then some (Bits.ofNat 32 number)
  else if offset == 4 then some AUDIT_ARCH_X86_64
  else if offset <ᵇ 16 then none
  else some ((args.getD (offset / 8 - 2) 0#64).slice (8 * (offset % 8)) 32)

/-- The action is in the upper half, and its data in the lower. Errors are capped. -/
def SeccompAction.decode (v : Bits 32) : Option SeccompAction :=
  let code := v.field 0 16
  let error := errno (min code MAX_ERRNO)
  ([(SECCOMP_RET_ALLOW, none), (SECCOMP_RET_LOG, none), (SECCOMP_RET_ERRNO, some error),
    (SECCOMP_RET_TRAP, some (trap (v.slice 0 16))),
    (SECCOMP_RET_KILL_THREAD, some (killThread SIGSYS)),
    (SECCOMP_RET_KILL_PROCESS, some killProcess)].lookup (v.toNat - code)).getD (some other)

def SeccompFilter.ofProgram (program : List U64) : SeccompFilter := fun number args =>
  match runBpf (seccompData number args) ⟨0#32, 0#32, [], 0⟩ program with
  | none => some .other
  | some v => SeccompAction.decode v

/-- Strict mode allows four calls and kills the thread at any other. -/
def SeccompFilter.strict : SeccompFilter := fun number _ =>
  if Sysno.among [.read, .write, .exit, .rt_sigreturn] number then none
  else some (.killThread SIGKILL)

/-! ## Adding a filter -/

/-- Linux's order, with what the model leaves out on top. -/
def severity : Option SeccompAction → Nat
  | none => 0
  | some (.errno _) => 1
  | some (.trap _) => 2
  | some (.killThread _) => 3
  | some .killProcess => 4
  | some .other => 5

/-- The harshest answer counts, and the newest among equals. No filter sees `Sysno.probes`. -/
def SeccompFilter.over (new old : SeccompFilter) : SeccompFilter := fun number args =>
  let newer := new number args
  let older := old number args
  if severity newer <ᵇ severity older || Sysno.probes.contains number then older else newer

/-- Nothing is claimed where they differ. -/
def SeccompFilter.agreed (one two : SeccompFilter) : SeccompFilter := fun number args =>
  if one number args == two number args then one number args else some .other

/-- No other thread has a filter that thread `i` lacks. -/
def State.canShareFilter (x : State) (i : Nat) : Bool :=
  x.dying || x.tasks.all (·.filterAdders.isPrefixOf (x.task i).filterAdders)

/-- Threads may have the old filter or the new one. -/
def beginFilter (i : Nat) (new : SeccompFilter) (shared : Bool) (x : State) : State :=
  let after := new.over (x.task i).seccomp
  expose i { x with
    tasks := x.tasks.map fun t => if shared then { t with seccomp := after.agreed t.seccomp } else t
    addingFilter := (i, shared) :: x.addingFilter }

/-- What a thread has after a call that began in `old`. -/
def endFilter (i : Nat) (new : SeccompFilter) (added : Bool) (old : State) (t : KernelTask) :
    KernelTask :=
  let caller := old.task i
  let same := (old.tasks.find? (·.filterAdders == t.filterAdders)).getD t
