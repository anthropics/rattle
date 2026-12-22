






















      (has flags (Bits.ofNat 64 SECCOMP_FILTER_FLAG_TSYNC))
      (world [u64At header 8, Bits.ofNat 64 count])
      demand (!(u.gpr.get .rax).bit 31)
      refreshRseq i (← get)
      when (← looksForSignals i) (modifyState (setSigpending i))
    (Bits.zext 256 (AUDIT_ARCH_X86_64 ++ (u.gpr.get .rax).slice 0 32 ++ u.rip))
    (SECCOMP_RET_KILL_PROCESS, some killProcess)].lookup (v.toNat - code)).getD (some other)
    (SECCOMP_RET_KILL_THREAD, some (killThread SIGSYS)),
    (SECCOMP_RET_TRAP, some (trap (v.slice 0 16))),
    (some (code.zext 32, 0#32))
    addFilter i (.ofProgram ((List.range count).map word))
    addingFilter := (i, shared) :: x.addingFilter }
    admitIf (· != 0#64 || !shared || y.canShareFilter i) a.result y))
    deliverSignal i u
    demand (!isErrno (u.gpr.get .rax))
    demand (code ≤ᵇ ERESTARTNOHAND)
    demand (mode.toNat == SECCOMP_MODE_FILTER)
    else { y with tasks := y.tasks.map done, addingFilter := y.addingFilter.filter (·.1 != i) }
    if !(← chance .zombieFound) && last then killBySigsys i u else exitThread i (.killed signo)
    if shared || t.thread == i then endFilter i new (result == 0#64) x t else t
    if y.dying then y
    KernelTask :=
    let bytes ← pinRead (u64At header 8) (8 * count)
    let count := (u64At header 0).field 0 16
    let header ← pinRead a 16
    let last := (← get).tasks.length == 1 && dumpsCore signo
    let word := fun k => u64At ((bytes.drop (8 * k)).take 8) 0
    modifyState (forceSigsys i u code)
    seccomp i SECCOMP_SET_MODE_FILTER 0#64 a
    syscallReturn i u (negErrno code)
    tasks := x.tasks.map fun t => if shared then { t with seccomp := after.agreed t.seccomp } else t
    when (asksToRepeat code) do
    { t with seccomp := new.over caller.seccomp, filterAdders := caller.filterAdders ++ [i] }
    { x with actions := x.actions.set SIGSYS ⟨SIG_DFL, SA_IMMUTABLE, 0#64, 0#64⟩ }
  ([(SECCOMP_RET_ALLOW, none), (SECCOMP_RET_LOG, none), (SECCOMP_RET_ERRNO, some error),
  demand (!isErrno (u.gpr.get .rax) || errnoOf (u.gpr.get .rax) <ᵇ ERESTARTSYS)
  demand (x.addingFilter.all (!shared && !·.2) && !(shared && x.forking))
  else
  else if offset <ᵇ 16 then none
  else if offset == 4 then some AUDIT_ARCH_X86_64
  else if op == SECCOMP_SET_MODE_STRICT && flags == 0#64 then addFilter i .strict false (world [a])
  else some ((args.getD (offset / 8 - 2) 0#64).slice (8 * (offset % 8)) 32)
  else some (.killThread SIGKILL)
  else world [a]
  else { t with seccomp := same.seccomp }
  exitGroup i (.killed SIGSYS)
  expose i { x with
  forceInfo i SIGSYS SYS_SECCOMP
  if added then
  if mode.toNat == SECCOMP_MODE_STRICT then seccomp i SECCOMP_SET_MODE_STRICT 0#64 0#64
  if offset == 0 then some (Bits.ofNat 32 number)
  if one number args == two number args then one number args else some .other
  if op == SECCOMP_SET_MODE_FILTER && a != 0#64 then
  if severity newer <ᵇ severity older || Sysno.probes.contains number then older else newer
  if Sysno.among [.read, .write, .exit, .rt_sigreturn] number then none
  let after := new.over (x.task i).seccomp
  let caller := old.task i
  let code := v.field 0 16
  let done := fun (t : KernelTask) =>
  let error := errno (min code MAX_ERRNO)
  let newer := new number args
  let older := old number args
  let result ← toWord (world.interpret (onReply fun a y =>
  let same := (old.tasks.find? (·.filterAdders == t.filterAdders)).getD t
  let world := fun more => external i .seccomp (Bits.ofNat 64 op :: flags :: more)
  let x ← getModifyState (beginFilter i new shared)
  match runBpf (seccompData number args) ⟨0#32, 0#32, [], 0⟩ program with
  modifyState fun x => forceSigsys i u 0#16
  modifyState fun y =>
  ofWord result
  void (deliverSignal i u)
  x.dying || x.tasks.all (·.filterAdders.isPrefixOf (x.task i).filterAdders)
  | .errno code => do
  | .killProcess => killBySigsys i u
  | .killThread signo => do
  | .other => unmodelled
  | .trap code => do
  | none => 0
  | none => some .other
  | some (.errno _) => 1
  | some (.killThread _) => 3
  | some (.trap _) => 2
  | some .killProcess => 4
  | some .other => 5
  | some v => SeccompAction.decode v
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Adding a filter -/
/-! ## Refused calls -/
/-! ## Running a filter -/
/-! Filters that a process puts on its own calls, and what happens in place of a refused call. -/
/-- A 16-byte header has the number of instructions and their address. The world checks them. No
/-- A filter that is `shared` goes to all threads with those of the caller. What it changes is
/-- An error that `asksToRepeat` does so if Linux looks for signals. A handler finds the registers
/-- Linux's order, with what the model leaves out on top. -/
/-- No other thread has a filter that thread `i` lacks. -/
/-- Nothing is claimed where they differ. -/
/-- Strict mode allows four calls and kills the thread at any other. -/
/-- The action is in the upper half, and its data in the lower. Errors are capped. -/
/-- The default action is fixed for good. -/
/-- The details are the address after the call, its number and the architecture. -/
/-- The harshest answer counts, and the newest among equals. No filter sees `Sysno.probes`. -/
/-- The input of a filter, by offset: the number of the call, the architecture, the address of the
/-- Threads may have the old filter or the new one. -/
/-- What a thread has after a call that began in `old`. -/
@[expose] public section
as they were at the call. Killing the only thread by SIGSYS acts as `killProcess`, unless Linux
call, which the model does not know, and the arguments. -/
def addFilter (i : Nat) (new : SeccompFilter) (shared : Bool) (world : M U64) : M U64 := do
def beginFilter (i : Nat) (new : SeccompFilter) (shared : Bool) (x : State) : State :=
def endFilter (i : Nat) (new : SeccompFilter) (added : Bool) (old : State) (t : KernelTask) :
def forceSigsys (i : Nat) (u : UserRegs) (code : Bits 16) : State → State :=
def killBySigsys (i : Nat) (u : UserRegs) : M UserRegs := do
def prctlSeccomp (i : Nat) (mode a : U64) : M U64 := do
def refuseSyscall (i : Nat) (u : UserRegs) : SeccompAction → M UserRegs
def seccomp (i : Nat) (op : Nat) (flags a : U64) : M U64 := do
def SeccompAction.decode (v : Bits 32) : Option SeccompAction :=
def seccompData (number : Nat) (args : List U64) (offset : Nat) : Option (Bits 32) :=
def SeccompFilter.agreed (one two : SeccompFilter) : SeccompFilter := fun number args =>
def SeccompFilter.ofProgram (program : List U64) : SeccompFilter := fun number args =>
def SeccompFilter.over (new old : SeccompFilter) : SeccompFilter := fun number args =>
def SeccompFilter.strict : SeccompFilter := fun number _ =>
def severity : Option SeccompAction → Nat
def State.canShareFilter (x : State) (i : Nat) : Bool :=
end X86.User.Linux
module
namespace X86.User.Linux
nor begin during a `fork`, as Linux copies filters later than pages. -/
public import X86User.Linux.Bpf
public import X86User.Linux.Return
row has the flag for a listener. What strict mode does to RDTSC is left to the claim (L20). -/
still counts a thread that is ending. -/
undefined until all have it, and for good in a dying process. It must not overlap another addition,
