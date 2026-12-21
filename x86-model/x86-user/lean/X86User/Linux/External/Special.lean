-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Sockets
public import X86User.Linux.Return

/-! Calls about the outside world that need more than a row of the table, other than those in
`Sockets`. `world` makes the call as its row describes it. If it fails, so does the call. -/

@[expose] public section
namespace X86.User.Linux

/-! ## Uses that are left out -/

/-- Success is undefined. -/
def onlyFailing (world : M U64) : M U64 := do
  void world
  unmodelled

/-- The model has one table of descriptors for a process, so a thread that takes a copy must be
alone. -/
def unshareFds (copies : Bool) (world : M U64) : M U64 := do
  demand (!copies || (← get).threads.length == 1)
  let result ← world
  when copies (modifyState ownFds)
  pure result

/-- The version must be known, or Linux would write to the header. -/
def capset (header : U64) (world : M U64) : M U64 := do
  failIfFaults (.word32 header .read)
  demand ([LINUX_CAPABILITY_VERSION_1, LINUX_CAPABILITY_VERSION_2,
    LINUX_CAPABILITY_VERSION_3].contains (← pinReadU32 header))
  world

/-- The options must not start with a byte from 1 to 6, the version of options that are not text. -/
def mount (options : U64) (world : M U64) : M U64 := do
  when (options != 0#64) do demand ((← pinRead options 1).all fun b => b == 0#8 || 6 <ᵇ b.toNat)
  world

/-- The query must have the usual size, and ask for no name or build ID. -/
def queryMaps (a : U64) (world : M U64) : M U64 := do
  let query ← pinRead a 104
  demand (u64At query 0 == 104#64 && u64At query 80 == 0#64)
  world

/-! ## Results that depend on the state -/

/-- A process keeps its parent while that has a thread that lives on. -/
def State.isParentId (x : State) (id : U64) : Bool :=
  let lives := fun (y : ProcessState) => !y.dying && !y.tasks.isEmpty
  match x.processes.find? fun y => some y.firstThread == x.parent && lives y with
  | some y => id == y.pid
  | none => id.toNat <ᵇ PID_MAX_LIMIT && id != x.pid

/-! ## Effects on the state -/

/-- A sleep may clear what there was to restart. -/
def nanosleep (i : Nat) (world : M U64) : M U64 := do
  modifyState (setRestart i .unknown)
  world

def unshare (kinds : U64) (world : M U64) : M U64 := do
  let result ← world
  modifyState fun x => { x with unshared := x.unshared ||| kinds }
  pure result

/-- If no kind is `given`, the model first asks for it, with a third argument of 1. Going on with a
function of the vDSO after joining a time namespace is undefined. Only the sole user of an address
space can join one. -/
def setns (i : Nat) (fd given : U64) : M U64 := do
  let kinds ← (if given == 0#64 then external i .setns [fd, given, 1#64] else pure given)
  let result ← unshare kinds (external i .setns [fd, given, 0#64])
  when (has kinds CLONE_NEWTIME) (modifyState fun x =>
    { x with interruptedVdso := if x.mmUsers.length == 1 then [] else x.interruptedVdso })
  pure result

/-! ## Sizes and addresses kept in memory -/

/-- The attributes start with their size, where zero stands for 48. Linux may write over a size
outside 48 to 56, and reads no further than a size that it refuses. -/
def setSchedAttr (i : Nat) (a : U64) (args : List U64) : M U64 := do
  let given ← pinReadU32 a
  let size := if given == 0 then SCHED_ATTR_SIZE_VER0 else given
  let sizeAt := if SCHED_ATTR_SIZE_VER0 ≤ᵇ size && size ≤ᵇ SCHED_ATTR_SIZE_VER1 then 0#64 else a
  let used := if SCHED_ATTR_SIZE_VER0 ≤ᵇ size && size ≤ᵇ pageBytes then size else 4
  external i .sched_setattr (args.take 3 ++ [Bits.ofNat 64 used, sizeAt])

