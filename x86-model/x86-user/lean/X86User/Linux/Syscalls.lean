






        else .between (min to x.brk) (max to x.brk))
        pidfd := arg 2, cgroup := 0#64 })
      (brk A cause (arg 0))
      (fun x => if to <ᵇ x.startBrk || x.stackInWay (.between x.brk to) then nowhere
      (populating (arg 1) (mmap A cause (arg 0) (arg 1) (arg 2) (arg 3) (arg 4) (arg 5)))
      (without 1 ((PageRange.rounded (arg 0) (arg 1)).count == 0))
      inDoubt i fun _ => fixed
      populating (arg 2) (mremap A cause i (arg 0) (arg 1) (arg 2) (arg 3) (arg 4))
      { flags := low 0, stack := arg 1, parentTid := arg 2, childTid := arg 3, tls := arg 4
    (clone scope i u ⟨flags ||| Bits.ofNat 64 SIGCHLD, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩)
    changingSpace (returnZero (mbind A cause (arg 0) (arg 1) (arg 3) ((Extent.nodes 4).bytes args)))
    cloneLike A cause i (low 0) (clone scope i u
    demand (low 0 == x.pid || !x.pidKnown (low 0))
    endBeforeUnmapping i named
    external i call (args ++ [Bits.ofBool 64 (low 0 == x.pid)])
    failIf (MLOCK_ONFAULT <ᵇ int 2) EINVAL
    if int 1 == SOL_SOCKET && int 2 == SO_ATTACH_FILTER then attachFilter i (arg 3) args else world
    if Signature.socketFamilies.contains (int 0) then world else onlyFailing world
    let fixed := if has (arg 3) MAP_FIXED then named else nowhere
    let fixed := if has (arg 3) MREMAP_FIXED then .of (arg 4) (arg 2) else nowhere
    let to := (arg 0).toNat
    let x ← get
    modifyState (expose i)
    narrowed (·.msyncFits (arg 0) (arg 1) (low 2))
    pselect i (arg 4) (arg 5) (select i call (low 0) (arg 4) args mark)
    remapping i
    remapping i (fun _ => fixed)
    remapping i (fun _ => if arg 3 == 0#64 && (arg 1).ult (arg 2) then nowhere else named) do
    remapping i (fun _ => named) (returnZero (munmap A cause (arg 0) (arg 1)))
    returnZero (mlock A cause (arg 0) (arg 1) (int 2 == MLOCK_ONFAULT))
    unshareFds (has (arg 2) (Bits.ofNat 64 CLOSE_RANGE_UNSHARE)) world
    withMaskAt i (arg 2) (arg 3) (arg 4) (external i call (args.set 3 mark))
  -- Memory
  -- Signals
  -- The outside world
  -- Threads and processes
  -- Waits for descriptors, some under another signal mask
  let arg := fun k => args.getD k 0#64
  let args := syscallArgs u
  let cause : SyscallArgs := ⟨call, args⟩
  let forks := fun flags => cloneLike A cause i flags
  let int := fun k => (arg k).field 0 32
  let low := fun k => Param.int.truncate (arg k)
  let named := PageRange.of (arg 0) (arg 1)
  let toProcess := findingChild i (low 0) world
  let without := fun k (unused : Bool) => external i call (if unused then args.set k 0#64 else args)
  let world := external i call args
  match call with
  notify (.answered call result)
  pure result
  | .accept4 => without 2 (arg 1 == 0#64)
  | .brk =>
  | .capset => capset (arg 0) world
  | .clock_nanosleep => nanosleep i (without 3 (has (arg 1) TIMER_ABSTIME))
  | .clone =>
  | .clone3 => clone3 A scope cause i u (arg 0) (arg 1)
  | .close_range => do
  | .epoll_pwait => withMaskAt i 0#64 (arg 4) (arg 5) (external i call (args.set 4 0#64))
  | .epoll_pwait2 => withMaskAt i (arg 3) (arg 4) (arg 5) (external i call (args.set 4 0#64))
  | .exit => exitThread i (.exited ((arg 0).slice 0 8))
  | .exit_group => exitGroup i (.exited ((arg 0).slice 0 8))
  | .fork => forks 0#64
  | .futex => futex i (arg 0) (arg 1) (arg 2) (arg 3) (arg 4) (arg 5)
  | .futex_waitv => futexWaitv i (arg 0) (int 1) (int 2) (arg 3) (int 4)
  | .get_robust_list => returnZero (getRobustList i (arg 0) (arg 1) (arg 2))
  | .getpid => do answer call (← get).pid
  | .getppid => narrowed State.isParentId world
  | .getrlimit => getRlimit (arg 0) (arg 1) world
  | .gettid => do answer call ((← get).task i).tid
  | .getxattrat | .setxattrat => xattrAt i call (arg 4) (arg 5) args
  | .ioctl => ioctl i (arg 0) (arg 1) (arg 2) args world
  | .kill => kill i (low 0) (int 1) toProcess
  | .lsm_get_self_attr => lsmGetSelfAttr i (arg 2) args
  | .madvise => changingSpace (returnZero (madvise A cause i (arg 0) (arg 1) (arg 2)))
  | .mbind =>
  | .membarrier => membarrier (int 0) (int 1)
  | .mincore => returnZero (mincore A cause (arg 0) (arg 1) (arg 2))
  | .mlock => changingSpace (returnZero (mlock A cause (arg 0) (arg 1) (onFault := false)))
  | .mlock2 => changingSpace do
  | .mlockall => returnZero (mlockall A cause (low 0))
  | .mmap =>
  | .mount => mount (arg 4) world
  | .mprotect => changingSpace (returnZero (mprotect A cause (arg 0) (arg 1) (arg 2)))
  | .mq_notify => mqNotify i (arg 0) (arg 1)
  | .mremap =>
  | .mseal => changingSpace (returnZero (mseal A cause (arg 0) (arg 1) (arg 2)))
  | .msgrcv => external i call (args.set 5 (arg 1 + 8#64))
  | .msgsnd => external i call (args.set 4 (arg 1 + 8#64))
  | .msync =>
  | .munlock => changingSpace (returnZero (munlock A cause (arg 0) (arg 1)))
  | .munlockall => returnZero munlockall
  | .munmap => do
  | .name_to_handle_at => nameToHandle i (arg 2) args
  | .nanosleep => nanosleep i world
  | .open_ | .mq_open => without 2 (!has (arg 1) WILL_CREATE)
  | .openat => without 3 (!has (arg 2) WILL_CREATE)
  | .pause => pause i
  | .pidfd_open => toProcess
  | .pidfd_send_signal => pidfdSendSignal (arg 2) world
  | .pkey_alloc => onlyFailing world
  | .ppoll => withTimeLeft i (arg 2) fun mark =>
  | .prctl => changingSpace (prctl i (int 0) (arg 1) (arg 2) (arg 3) world)
  | .preadv2 | .pwritev2 => without 4 true
  | .prlimit64 => changingSpace (prlimit i (low 0) (arg 1) (arg 2) (arg 3))
  | .process_vm_writev => do
  | .pselect6 => withTimeLeft i (arg 4) fun mark =>
  | .recvfrom => recvfrom args world
  | .recvmmsg => recvmmsg i (arg 0) (arg 1) (int 2) (arg 3) (arg 4)
  | .recvmsg => recvmsg i (arg 0) (arg 1) (arg 2)
  | .rseq => returnZero (rseq i (arg 0) (arg 1) (arg 2) (arg 3))
  | .rt_sigaction => returnZero (sigaction (int 0) (arg 1) (arg 2) (arg 3))
  | .rt_sigpending => returnZero (sigpending i (arg 0) (arg 1))
  | .rt_sigprocmask => returnZero (sigprocmask A i (int 0) (arg 1) (arg 2) (arg 3))
  | .rt_sigqueueinfo => sigqueue i (low 0) (low 0) (shared := true) (int 1) (arg 2) toProcess
  | .rt_sigsuspend => do withTemporaryMask i (← readSigset (arg 0) (arg 1)) (pause i)
  | .rt_sigtimedwait => do sigtimedwait i (arg 1) (arg 2) (← readSigset (arg 0) (arg 3))
  | .rt_tgsigqueueinfo => sigqueue i (low 0) (low 1) (shared := false) (int 2) (arg 3) world
  | .sched_setattr => setSchedAttr i (arg 1) args
  | .sched_yield => answer call 0#64
  | .seccomp => seccomp i (int 0) (low 1) (arg 2)
  | .select => withTimeLeft i (arg 4) (select i call (low 0) (arg 4) args)
  | .semctl => if int 2 == GETALL || int 2 == SETALL then allSemaphores i (arg 0) args else world
  | .sendmmsg => sendmmsg i (arg 0) (arg 1) (int 2) (arg 3)
  | .sendmsg => sendmsg i (arg 0) (arg 1) (arg 2)
  | .sendto => without 5 (arg 4 == 0#64)
  | .set_mempolicy_home_node => changingSpace (returnZero (setHomeNode A cause (arg 0) (arg 1)))
  | .set_robust_list => returnZero (setRobustList i (arg 0) (arg 1))
  | .set_tid_address => setTidAddress i (arg 0)
  | .setns => setns i (arg 0) (low 1)
  | .setrlimit => changingSpace (setRlimit (arg 0) (arg 1) 0#64 world)
  | .setsid => narrowed (fun x result => isErrno result || result == x.pid) world
  | .setsockopt =>
  | .shmat => remapping i (fun _ => nowhere) (shmat A cause i (low 0) (arg 1) (low 2))
  | .shmdt => remapping i (fun _ => nowhere) (returnZero (shmdt A cause i (arg 0)))
  | .sigaltstack => returnZero (sigaltstack i (u.gpr.get .rsp) (arg 0) (arg 1))
  | .socket | .socketpair =>
  | .statmount | .listmount => askMounts i call (arg 0) args
  | .tgkill => tkill i (·.pid == low 0) (low 0) (low 1) (int 2) world
  | .timer_create => timerCreate i (arg 1) args
  | .tkill => tkill i (·.hasTid (low 0)) (low 0) (low 0) (int 1) world
  | .unshare => unshareFds (has (arg 0) CLONE_FILES) (unshare (arg 0) world)
  | .vfork => forks (CLONE_VM ||| CLONE_VFORK)
  | .wait4 => waitFor i false [arg 1, arg 3] world
  | .waitid => waitid i (arg 2) (arg 4) (without 1 (int 0 == P_ALL))
  | _ => world
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The list of system calls. -/
/-- The calls that change no register but RAX. `world` passes the call on by its row in
@[expose] public section
`External/Rows`, and `without` first clears an argument that Linux ignores. -/
def answer (call : Sysno) (result : U64) : M U64 := do
def doSyscall (i : Nat) (u : UserRegs) (call : Sysno) : M U64 :=
end X86.User.Linux
module
namespace X86.User.Linux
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
variable (A : Allocator) (scope : Scope)
