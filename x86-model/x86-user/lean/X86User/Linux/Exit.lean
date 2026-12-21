


















           ending := x.tasks.filter (·.thread == i) ++ x.ending.filter (·.thread != i)
           lastMasks := last ++ x.lastMasks.filter (·.1 != id)
           lastStacks := stack :: x.lastStacks.filter (· != stack)
           pending := x.pending.filter fun g => g.processDirected || g.target != id }
        (store32 t.clearChildTid 0#32)
      growToRefused x.mm [.word32 t.clearChildTid .write]
      if x.alone then root else none⟩
      wakeOne (.shared t.clearChildTid)
      when (!x.mustFault .write t.clearChildTid || t.clearChildTid.field 0 2 != 0)
    (t.tid, if t.savedMask.isNone && !x.dying then some t.blocked else none)
    let x ← get
    releaseThreadMemory (x.task i) (dying := true)
    syncAndExit i status
    when (!(← leavesWord x t)) do
    { removeTask i x with threads := x.threads.filter (· != i), family := x.familyWithout i }
    || x.tasks.any fun t => t.clearChildTid != 0#64 || t.robustList != 0#64 || t.exposed
    ⟨{ dropProcess left with rootStatus := root }, some (.finished final),
  .exit (.thread (processEnd i status))
  drain
  else
  else
  else .exit (.thread (threadEnd i status))
  else .exit (.thread fun y => processEnd i status { y with groupExit := none })
  else if x.exitObservable then endProcess i status
  else pure ((prompt && x.isInternalFutex key) || (unseen && !x.validKey key))
  exitRobustList t
  if !left.threads.isEmpty then ⟨left, some .threadExited, none⟩
  if (removeTask i x).tasks.isEmpty then syncAndExit i status
  if last && x.sharedAt key.address.toNat 4 then chance .lastUser
  if x.dying then exitThread i status
  if x.dying then exitThread i status
  if x.isRoot && x.alone then ⟨x, none, ending.groupExit⟩ else threadEnd i status ending
  let ending := setGroupExit status x
  let final := x.groupExit.getD status
  let id := (x.task i).tid
  let key := FutexKey.shared t.clearChildTid
  let last := (x.current :: x.sharers).all fun y => y.dying || y.tasks.isEmpty
  let last := (x.tasks.filter (·.thread == i)).map fun t =>
  let left :=
  let prompt := x.dying && !x.endsLate && !x.inVfork
  let root := if x.isRoot then some final else x.rootStatus
  let stack := (x.task i).altStack.size
  let unseen := x.sharers.isEmpty && x.tasks.all (·.thread == t.thread) && !x.files.any (·.shared)
  let x ← get
  let x ← getModifyState (removeTask i)
  let x ← getModifyState fun y => if y.dying then y else setGroupExit status y
  pure ((← getModifyState (updateTask i fun t => { t with clearChildTid := a })).task i).tid
  releaseThreadMemory (x.task i) x.dying
  request (.unpin fun _ => false)
  syncFiles
  unpinAndDrain
  unpinAndDrain
  when (!dying) (releasePiLocks t.thread)
  when (t.clearChildTid != 0#64) do
  when (← chance .endHeard) (notify (.ending (some status)))
  when (← get).writesFiles (askEvenIfDying .syncAtExit)
  x.writesFiles || !x.alone
  { x with tasks := x.tasks.filter (·.thread != i), picked := none
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The end of a thread or process. -/
/-- A process ends with its last thread, and the run with the last process. -/
/-- Files may be written, other processes are left, or the end of a thread in `tasks` touches memory
/-- If `exitObservable`, threads end one by one, each when it would next leave the kernel. The first
/-- If the first process is alone, the run ends without waiting for its other threads. -/
/-- The last mask is kept, unless a call that waits under another mask was cut short or the thread
/-- The last user of the space may leave alone the word to clear, which shows if it is shared. A
/-- The state without the current process, unless it is the last. -/
/-- The world may hear of the end before any thread does. -/
/-- The world takes a last look at what was stored in files. -/
/-- What Linux does to memory at the end of a thread. It ignores a fault on the word to clear. In a
@[expose] public section
`dying` process no waiter returns with a lock. -/
caller ends the process, unless it is already dying. -/
def dropProcess (x : State) : State := ((x.focus x.spacesLeft fun _ => true).map pruneCache).getD x
def endProcess (i : Nat) (status : ExitStatus) : M α := do
def exitGroup (i : Nat) (status : ExitStatus) : M α := do
def exitThread (i : Nat) (status : ExitStatus) : M α := do
def leavesWord (x : State) (t : KernelTask) : M Bool :=
def processEnd (i : Nat) (status : ExitStatus) (x : State) : ThreadEnd interface State :=
def releaseThreadMemory (t : KernelTask) (dying : Bool) : M Unit := do
def removeTask (i : Nat) (x : State) : State :=
def setTidAddress (i : Nat) (a : U64) : M U64 := do
def State.exitObservable (x : State) : Bool :=
def syncAndExit (i : Nat) (status : ExitStatus) : M α := do
def syncFiles : M Unit := do
def threadEnd (i : Nat) (status : ExitStatus) (x : State) : ThreadEnd interface State :=
def unpinAndDrain : M Unit := do
dying process counts as leaving a private word, unless it `endsLate` or `vfork` made it. With
end X86.User.Linux
module
namespace X86.User.Linux
no other thread and no shared mapping no one can see the store, so a bad word is passed over. -/
or may cut a call. -/
public import X86User.Linux.Children
public import X86User.Linux.Robust
variable {α : Type}
was told to end. -/
