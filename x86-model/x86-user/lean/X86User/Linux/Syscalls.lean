-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Special
public import X86User.Linux.Fork
public import X86User.Linux.Membarrier
public import X86User.Linux.Mm.Madvise
public import X86User.Linux.Mm.Mlock
public import X86User.Linux.Mm.Mprotect
public import X86User.Linux.Mm.Mremap
public import X86User.Linux.Mm.Msync
public import X86User.Linux.Mm.Remapping
public import X86User.Linux.Prctl
public import X86User.Linux.Rlimit
public import X86User.Linux.Seccomp
public import X86User.Linux.Signal.Calls
public import X86User.Linux.Wait

/-! The list of system calls. -/

@[expose] public section
namespace X86.User.Linux

def answer (call : Sysno) (result : U64) : M U64 := do
  notify (.answered call result)
  pure result

variable (A : Allocator) (scope : Scope)

/-- The calls that change no register but RAX. `world` passes the call on by its row in
`External/Rows`, and `without` first clears an argument that Linux ignores. -/
def doSyscall (i : Nat) (u : UserRegs) (call : Sysno) : M U64 :=
  let args := syscallArgs u
  let cause : SyscallArgs := ⟨call, args⟩
  let arg := fun k => args.getD k 0#64
  let int := fun k => (arg k).field 0 32
  let low := fun k => Param.int.truncate (arg k)
  let world := external i call args
  let without := fun k (unused : Bool) => external i call (if unused then args.set k 0#64 else args)
  let toProcess := findingChild i (low 0) world
  let named := PageRange.of (arg 0) (arg 1)
  let forks := fun flags => cloneLike A cause i flags
    (clone scope i u ⟨flags ||| Bits.ofNat 64 SIGCHLD, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩)
  match call with
  -- Memory
  | .mmap =>
    let fixed := if has (arg 3) MAP_FIXED then named else nowhere
    remapping i (fun _ => fixed)
      (populating (arg 1) (mmap A cause (arg 0) (arg 1) (arg 2) (arg 3) (arg 4) (arg 5)))
  | .mprotect => changingSpace (returnZero (mprotect A cause (arg 0) (arg 1) (arg 2)))
  | .mseal => changingSpace (returnZero (mseal A cause (arg 0) (arg 1) (arg 2)))
  | .munmap => do
    endBeforeUnmapping i named
    remapping i (fun _ => named) (returnZero (munmap A cause (arg 0) (arg 1)))
  | .shmat => remapping i (fun _ => nowhere) (shmat A cause i (low 0) (arg 1) (low 2))
  | .shmdt => remapping i (fun _ => nowhere) (returnZero (shmdt A cause i (arg 0)))
  | .brk =>
    let to := (arg 0).toNat
    remapping i
      (fun x => if to <ᵇ x.startBrk || x.stackInWay (.between x.brk to) then nowhere
        else .between (min to x.brk) (max to x.brk))
      (brk A cause (arg 0))
  | .mremap =>
    let fixed := if has (arg 3) MREMAP_FIXED then .of (arg 4) (arg 2) else nowhere
    remapping i (fun _ => if arg 3 == 0#64 && (arg 1).ult (arg 2) then nowhere else named) do
      inDoubt i fun _ => fixed
      populating (arg 2) (mremap A cause i (arg 0) (arg 1) (arg 2) (arg 3) (arg 4))
  | .mincore => returnZero (mincore A cause (arg 0) (arg 1) (arg 2))
  | .madvise => changingSpace (returnZero (madvise A cause i (arg 0) (arg 1) (arg 2)))
  | .mlock => changingSpace (returnZero (mlock A cause (arg 0) (arg 1) (onFault := false)))
  | .mlock2 => changingSpace do
    failIf (MLOCK_ONFAULT <ᵇ int 2) EINVAL
    returnZero (mlock A cause (arg 0) (arg 1) (int 2 == MLOCK_ONFAULT))
  | .munlock => changingSpace (returnZero (munlock A cause (arg 0) (arg 1)))
  | .mlockall => returnZero (mlockall A cause (low 0))
  | .munlockall => returnZero munlockall
  | .mbind =>
    changingSpace (returnZero (mbind A cause (arg 0) (arg 1) (arg 3) ((Extent.nodes 4).bytes args)))
  | .set_mempolicy_home_node => changingSpace (returnZero (setHomeNode A cause (arg 0) (arg 1)))
  | .getrlimit => getRlimit (arg 0) (arg 1) world
  | .setrlimit => changingSpace (setRlimit (arg 0) (arg 1) 0#64 world)
  | .prlimit64 => changingSpace (prlimit i (low 0) (arg 1) (arg 2) (arg 3))
  -- Threads and processes
  | .clone =>
    cloneLike A cause i (low 0) (clone scope i u
      { flags := low 0, stack := arg 1, parentTid := arg 2, childTid := arg 3, tls := arg 4
        pidfd := arg 2, cgroup := 0#64 })
  | .clone3 => clone3 A scope cause i u (arg 0) (arg 1)
