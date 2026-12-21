
































      failIf (lasts && error == ERESTARTNOHAND) EINTR
    external i .mq_notify [queue, a, 16#64, cookie]
    let cookie := if (u64At event 8).field 32 32 == SIGEV_THREAD then u64At event 0 else 0#64
    let event ← pinRead a 16
    let lasts := (u64At time 0).sext 128 * 1000000#128 + (u64At time 8).sext 128 != 0#128
    let time ← pinRead limit 16
    LINUX_CAPABILITY_VERSION_3].contains (← pinReadU32 header))
    M U64 := do
    modifyState (expectFaults i parts)
    onFail (ensuring (wait 2#64) (modifyState (expectAsIn i x))) fun error =>
    { x with interruptedVdso := if x.mmUsers.length == 1 then [] else x.interruptedVdso })
  Buffer.accessible ⟨a, 64, .read⟩ x.space || (x.mayGrowTo (pageOf a) && !x.mustFault .read a)
  demand (!copies || (← get).threads.length == 1)
  demand ([LINUX_CAPABILITY_VERSION_1, LINUX_CAPABILITY_VERSION_2,
  demand (size == 16#64)
  demand (u64At query 0 == 104#64 && u64At query 80 == 0#64)
  else external i .mq_notify [queue, a, 64#64, 0#64]
  else if kind == FS_IOC_FIEMAP then mapExtents i a args
  else if kind == PROCMAP_QUERY then queryMaps a world else world
  else if kind == SIOCETHTOOL then ethtool i fd command a
  else if kind == SIOCGIFCONF then listInterfaces i fd command a
  else wait (← external i .select [count, 0#64, 0#64, 0#64, limit, mark + 1#64])
  else wait 0#64
  external i .ioctl (args.set 3 (Bits.ofNat 64 (32 + 56 * count)))
  external i .lsm_get_self_attr (args.set 4 (Bits.ofNat 64 (max room 32)))
  external i .name_to_handle_at (args.set 5 (Bits.ofNat 64 (8 + min size MAX_HANDLE_SZ)))
  external i .sched_setattr (args.take 3 ++ [Bits.ofNat 64 used, sizeAt])
  external i .semctl (args.set 4 (count + count))
  external i .timer_create (args.set 3 (if whole then 20#64 else 64#64))
  external i call (args.set 4 (Bits.ofNat 64 (max 4 (min size pageBytes))))
  external i call (args.take 4 ++ [u64At header 0, u64At header 8, u64At header 8 >>> 32])
  failIfFaults (.word32 header .read)
  if (← get).sigeventReadable a then
  if Buffer.accessible ⟨limit, 16, .read⟩ x.space && parts.all x.bufferMustFault then
  if count.toNat ≤ᵇ FD_SETSIZE then wait count
  if fd.bit 31 then fail EBADF
  let count ← external i .semctl [set, 0#64, Bits.ofNat 64 GETALL, 0#64, 0#64]
  let count ← pinReadU32 (a + 24#64)
  let given ← pinReadU32 a
  let header ← copyFromUser a 16
  let kind := command.field 0 32
  let kinds ← (if given == 0#64 then external i .setns [fd, given, 1#64] else pure given)
  let lives := fun (y : ProcessState) => !y.dying && !y.tasks.isEmpty
  let parts := splitByPage ⟨limit, 16, .write⟩
  let query ← pinRead a 104
  let result ← unshare kinds (external i .setns [fd, given, 0#64])
  let result ← world
  let result ← world
  let room ← pinReadU32 size
  let size := if given == 0 then SCHED_ATTR_SIZE_VER0 else given
  let size ← pinReadU32 a
  let size ← pinReadU32 handle
  let sizeAt := if SCHED_ATTR_SIZE_VER0 ≤ᵇ size && size ≤ᵇ SCHED_ATTR_SIZE_VER1 then 0#64 else a
  let used := if SCHED_ATTR_SIZE_VER0 ≤ᵇ size && size ≤ᵇ pageBytes then size else 4
  let wait := fun most => external i call ((args.set 0 most).set 5 mark)
  let whole := (← get).sigeventReadable a
  let x ← get
  match x.processes.find? fun y => some y.firstThread == x.parent && lives y with
  modifyState (setRestart i .unknown)
  modifyState fun x => { x with unshared := x.unshared ||| kinds }
  pure result
  pure result
  pure result
  unmodelled
  void world
  when (has kinds CLONE_NEWTIME) (modifyState fun x =>
  when (options != 0#64) do demand ((← pinRead options 1).all fun b => b == 0#8 || 6 <ᵇ b.toNat)
  when copies (modifyState ownFds)
  world
  world
  world
  world
  | none => id.toNat <ᵇ PID_MAX_LIMIT && id != x.pid
  | some y => id == y.pid
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## `ioctl` -/
/-! ## Effects on the state -/
/-! ## Results that depend on the state -/
/-! ## Sizes and addresses kept in memory -/
/-! ## Sizes that only the world knows -/
/-! ## Time limits that are read-only -/
/-! ## Uses that are left out -/
/-! Calls about the outside world that need more than a row of the table, other than those in
/-- A 16-byte header has the address of the value, its size and flags. -/
/-- A 32-byte header gives the number of 56-byte extents that fit after it. -/
/-- A handle starts with its size, not counting the first eight bytes. -/
/-- A process keeps its parent while that has a thread that lives on. -/
/-- A sleep may clear what there was to restart. -/
/-- If no kind is `given`, the model first asks for it, with a third argument of 1. Going on with a
/-- Linux copies all 64 bytes of a `sigevent` and uses the first few. The request has only those if
/-- Linux looks no further than the table of descriptors reaches. Above `FD_SETSIZE` the model first
/-- Linux may read a 32-byte header, whatever size is given. -/
/-- Linux stores the time left last. If that faults, the call keeps its result but does not start
/-- Linux uses 16 bytes of the event. For `SIGEV_THREAD` the first eight are the address of the
/-- Linux uses 20 bytes of the event. -/
/-- Success is undefined. -/
/-- The attributes start with their size, where zero stands for 48. Linux may write over a size
/-- The model first asks how many semaphores the set has, by a `GETALL` with nulls. Each value has
/-- The model has one table of descriptors for a process, so a thread that takes a copy must be
/-- The options must not start with a byte from 1 to 6, the version of options that are not text. -/
/-- The query must have the usual size, and ask for no name or build ID. -/
/-- The question about mounts starts with its size. -/
/-- The version must be known, or Linux would write to the header. -/
@[expose] public section
`Sockets`. `world` makes the call as its row describes it. If it fails, so does the call. -/
abbrev State.sigeventReadable (x : State) (a : U64) : Bool :=
again. It stores nothing for a limit of zero, where `select` carries whole seconds from the
all are promised or the stack may grow to the first, and else all 64, to meet the fault. -/
alone. -/
asks how far that is, by a `select` with 1 added to the sixth argument. -/
bytes to send. -/
def allSemaphores (i : Nat) (set : U64) (args : List U64) : M U64 := do
def askMounts (i : Nat) (call : Sysno) (a : U64) (args : List U64) : M U64 := do
def capset (header : U64) (world : M U64) : M U64 := do
def ioctl (i : Nat) (fd command a : U64) (args : List U64) (world : M U64) : M U64 :=
def lsmGetSelfAttr (i : Nat) (size : U64) (args : List U64) : M U64 := do
def mapExtents (i : Nat) (a : U64) (args : List U64) : M U64 := do
def mount (options : U64) (world : M U64) : M U64 := do
def mqNotify (i : Nat) (queue a : U64) : M U64 := do
def nameToHandle (i : Nat) (handle : U64) (args : List U64) : M U64 := do
def nanosleep (i : Nat) (world : M U64) : M U64 := do
def onlyFailing (world : M U64) : M U64 := do
def queryMaps (a : U64) (world : M U64) : M U64 := do
def select (i : Nat) (call : Sysno) (count limit : U64) (args : List U64) (mark : U64) :
def setns (i : Nat) (fd given : U64) : M U64 := do
def setSchedAttr (i : Nat) (a : U64) (args : List U64) : M U64 := do
def State.isParentId (x : State) (id : U64) : Bool :=
def timerCreate (i : Nat) (a : U64) (args : List U64) : M U64 := do
def unshare (kinds : U64) (world : M U64) : M U64 := do
def unshareFds (copies : Bool) (world : M U64) : M U64 := do
def withTimeLeft (i : Nat) (limit : U64) (wait : (mark : U64) → M U64) : M U64 := do
def xattrAt (i : Nat) (call : Sysno) (a size : U64) (args : List U64) : M U64 := do
end X86.User.Linux
fraction. The last argument of the row is 2 if the limit is read-only. -/
function of the vDSO after joining a time namespace is undefined. Only the sole user of an address
module
namespace X86.User.Linux
outside 48 to 56, and reads no further than a size that it refuses. -/
public import X86User.Linux.External.Sockets
public import X86User.Linux.Return
space can join one. -/
two bytes. -/
