


















      demand (validTimespec (← pinRead (u.gpr.get .r10) 16))
      returnLive i u (← get)
      reuseFreed page
      signalPageFault i u la kind (extendStack page x.mm)
    && Bits.subsetOf (word 16 ||| u.systemFlags.toBits) 0xFFFFFFFF00010ED7#64)
    && word 0 != 0#64 && [word 0, word 24].all (← get).isUserAddress
    demand (args == syscallArgs u)
    demand (unassigned (← get).boot.calls (callNumber u))
    demand u.systemFlags.ac
    demandNotEmulated u.rip
    dispatch A scope i { u with gpr := u.gpr.set .rax number }
    dropLazyFree page
    else dispatch A scope i u
    else exitToUser i u
    exitToUser i u
    faultIn A ⟨page, 1⟩
    faultIn A ⟨page, 1⟩
    g.signo == SIGSEGV && !g.processDirected && (x.task i).accepts g
    if callNumber u == Sysno.restart_syscall.number then restartSyscall A scope i u
    if x.mustFault (if kind == .execute then .read else kind) la then
    if ← askToGrow A page then exitToUser i u else refuse
    M UserRegs := do
    modifyMm (extendStack page)
    orRetry i u do
    returnLive i u (← get)
    rip := word 0, gpr := u.gpr.set .rsp (word 24), flags := .ofBits (word 16) }
    signal SIGBUS BUS_ADRALN 0#64
    signalFault i (clearResume u) e.vector [] SIGSEGV SI_KERNEL 0#64
    syscallReturn i u (negErrno ENOSYS)
    when (number.field 0 32 == Sysno.futex.number) do
    || (calls ≤ᵇ number && (number <ᵇ X32_SYSCALL_BIT || X32_SYSCALL_BIT + max calls 548 ≤ᵇ number))
    || (kind == .read && (inBreakpointGate la || atUserCodeEntry la))
    || x.files.any (·.frames.contains frame)
    || x.triesToGrow page then .emulated
  -- Frames not yet used, and those of files.
  ahead x := if A.demandPaged then .const none else x.stackAhead
  clobberOnReturn { clearResume u with
  demand ((word 8).slice 0 16 == USER_CS && (word 32).slice 0 16 == USER_DS
  demand ((← pinRead u.rip 2) == [0x48#8, 0xCF#8] && sp.field 0 3 == 0 && !A.demandPaged)
  effectOf x a := ⟨actionReads a x, actionWrites a x, actionNext a x⟩
  else
  else .unspecified
  else if (← chance .fails) && !x.mustGrowTo page then refuse
  else if A.demandPaged then
  else if acc.kind == .read && (x.space.lingering page).isSome then
  else if acc.kind == .write && x.lazyFree page then
  else if readsBreakpointGate la acc then breakpoint i u
  else if readsUserCodeEntry la acc then iret A i u
  else if x.mustFault acc.kind la then signalPageFault i u la acc.kind x.mm
  else if x.mustFault kind la || (A.demandPaged && x.untouched (.of la 1#64) != 0) then .faults
  else if x.pastEof acc.kind page then orRetry i u (signalPageFault i u la acc.kind x.mm)
  else if x.triesToGrow page then faultBelowStack A i u la acc.kind x
  else runVdso i u x
  enter i u entry := touchingBuffers A (enter A scope i u entry)
  forgets x frame := x.nextFrame ≤ᵇ frame || x.shared.get frame
  hasTiles x i := some (x.task i).hasTiles
  if (kind == .execute && x.vdso.contains page) || (kind == .write && x.lazyFree page)
  if (x.space.lookup acc.kind la.toNat).isSome then
  if (← chance .fails) && due then deliverSignal i u
  if ← boundedChance i .mmap .fails then exitToUser i u else serve
  let due := x.pending.any fun g =>
  let page := pageOf la
  let page := pageOf la
  let page := pageOf la
  let refuse := signalPageFault i u la kind x.mm
  let signal := signalFault i u e.vector []
  let sp := u.gpr.get .rsp
  let word := u64At (← pinRead sp 40)
  let x ← get
  Loads := Loads
  match ((← get).task i).seccomp (callNumber u) (syscallArgs u) with
  match ((← getModifyState (setRestart i .unknown)).task i).restartBlock with
  match e with
  match Sysno.decode (callNumber u) with
  request (.flushCode fun _ thread _ => thread == i)
  signalPending := State.signalPending
  space := residentSpace A
  Sysno.unimplemented.contains number || (337 ≤ᵇ number && number <ᵇ 424)
  unpromised := unpromised A
  viewOf := switchTo
  | .again number args => do
  | .alignmentCheck _ => do
  | .debug .singleStep => signalFault i (clearResume u) e.vector [] SIGTRAP TRAP_TRACE u.rip
  | .divideError => signal SIGFPE FPE_INTDIV u.rip
  | .fault e => fault A i u e
  | .forked => retFromFork i u
  | .generalProtection ⟨.none, _⟩ => do
  | .interrupt => exitToUser i u
  | .interrupted => syscallReturn i u (negErrno EINTR)
  | .invalidOpcode => signal SIGILL ILL_ILLOPN u.rip
  | .pageFault la acc _ => pageFault A i u la acc
  | .signal => deliverSignal i u
  | .simdError => floatFault i u e u.mxcsr.raised u.mxcsr.masked
  | .stackFault c => signalFault i u e.vector [(Sigframe.err, c.toBits)] SIGBUS SI_KERNEL 0#64
  | .syscall => syscall A scope i u
  | .unknown => unmodelled
  | .x87Error => floatFault i u e u.x87.status.raised u.x87.control.masked
  | .xfd _ => tileFault i u
  | _ => unmodelled
  | none =>
  | none => do
  | some .arch_prctl => archPrctl i u ((u.gpr.get .rdi).field 0 32) (u.gpr.get .rsi)
  | some .execve => execve scope i u
  | some .execveat => execveat scope i u
  | some .rseq => do rseqReturn i u (← toWord (doSyscall A scope i u .rseq))
  | some .rt_sigreturn => sigreturn i u
  | some action => refuseSyscall i u action
  | some call => do syscallReturn i u (← toWord (doSyscall A scope i u call))
(`pagingError`). -/
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Linux. A call or flag that `syscall` does not cover and a bad pointer given to a call are
/-- A 64-bit IRET to user code, from a frame as Linux would make it, with no system flag but IF and
/-- A fault may end with no signal and no change here, as when Linux gives up on it or maps a page
/-- A fault on a promised page is paging: the instruction starts again. The vDSO is not executable
/-- Linux refuses to grow the stack, or grows it and starts the instruction again if the new page
/-- Linux with allocator `A`, for the processes in `scope`. -/
/-- Numbers of no call. Besides `Sysno.unimplemented`, Linux skips 337 to 423 and has none from
/-- Running the vDSO, writing to a freed page, growing the stack and the table reads of INT 3 and
/-- Runs the interrupted call again. The time of a futex wait must still be valid. -/
547. -/
@[expose] public section
`calls` up. Left out are those of x32, which adds `X32_SYSCALL_BIT` and has calls of its own up to
`failIfFaults` and `marshalFault`. A fault on an access that is `unspecified` is undefined too,
abbrev linux : Kernel Linux.interface Linux.State := Linux.kernel .any .alone
again, so its pages must not have just appeared, as zeros or on demand. -/
allows the access (a fetch counts as a load). A SEGV that is due may stand for a refusal
def dispatch (i : Nat) (u : UserRegs) : M UserRegs :=
def enter (i : Nat) (u : UserRegs) : KernelEntry → M UserRegs
def fault (i : Nat) (u : UserRegs) (e : Exception) : M UserRegs :=
def faultBelowStack (i : Nat) (u : UserRegs) (la : U64) (kind : AccessKind) (x : State) :
def iret (i : Nat) (u : UserRegs) : M UserRegs := do
def kernel : Kernel interface State where
def orRetry (i : Nat) (u : UserRegs) (serve : M UserRegs) : M UserRegs := do
def pageFault (i : Nat) (u : UserRegs) (la : U64) (acc : Access) : M UserRegs := do
def restartSyscall (i : Nat) (u : UserRegs) : M UserRegs := do
def syscall (i : Nat) (u : UserRegs) : M UserRegs := do
def unassigned (calls number : Nat) : Bool :=
def unpromised (x : State) (kind : AccessKind) (la : U64) : Unpromised :=
end Linux
end X86.User
faults there may find it dropped. `runVdso` leaves any other `unspecified` fault undefined. -/
in the space, so a call to it arrives as a fault, as does a write to a freed page. A load that
IRET are emulated. Other accesses fault if `mustFault`, or if `A` is `demandPaged` and the page is
module
namespace X86.User.Linux
past the end, but not for ever. The count is kept under `mmap`. -/
public import X86User.Linux.Execve.Call
public import X86User.Linux.Signal.Fault
public import X86User.Linux.Syscalls
public import X86User.Linux.WorldActions
public import X86User.Machine.Entry
public import X86User.Machine.Kernel
RF. It serializes. This is user code, so it returns even in a dying process. The frame is read
undefined, unless a definition gives the error, as for `unassigned` numbers, `probeReadable`,
unless `pageFault` serves it. -/
untouched. -/
variable (A : Allocator) (scope : Scope)
