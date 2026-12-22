















    demand (reused || !found.2.mapsAny (.around a size) fun _ => true)
    failIf (!pending || found.2.mustFault .read a) EFAULT
    handleFutexDeath id (entryAddress entry + offset) taking (entry.bit 0)
    let next ← (loadWord (entryAddress entry)).attempt
    let v ← (if heldBy id first then markOwnerDied id a found.2 else pure first)
    visit entry
    walkRobustList (← orFail next) head visit left
    when (if heldBy id v then v.msb else pending && (v.field 0 30 == 0 || !v.msb)) wake
    when (← chance .countsAsMapped) wake
    { x with piLocks := x.piLocks.map disown, ending := x.ending.filter (·.thread != i) }
  change32 a fun v => if heldBy id v then lockWord 0#64 true v.msb else v
  copyToUser head (x.task i).robustList.toBytes
  copyToUser size (Bits.toBytes 24#64)
  demand ((found.1.isSome && found.2.validKey key) || !found.2.hasWaiters key)
  demand (a.field 0 3 == 0)
  demand (thread.field 0 32 == 0)
  demand (x.isInternalFutex key || !x.waitingOnMany.any (x.queuedAt · key))
  demandUserAddress head
  drain
  failIf (size != 24#64) EINVAL
  failIf (x.mustFault .write a) EFAULT
  failIf found.1.isNone EFAULT
  failIf key.malformed EINVAL
  if x.isExternalFutex key then askEvenIfDying q else void (toWord (wakeWaiters key 1))
  inAnyOrder release (List.range keys.length) keys.length
  let args := [FUTEX_WAKE, 1, 0, 0, key.mask.toNat].map fun k => .value (Bits.ofNat 64 k)
  let disown := fun (l : PiLock) => { l with owner := l.owner.filter (· != i) }
  let first ← loadWord head
  let found ← peek ⟨a, size, .read⟩
  let found ← probe a 4 pending
  let found ← probe a 8 (reused := false)
  let key := FutexKey.shared a
  let keys := (← get).piLocks.map (·.key)
  let offset ← loadWord (head + 8#64)
  let pending ← loadWord (head + 16#64)
  let q := Request.syscall .futex (x.futexFileArg key :: args) false
  let release := fun entry taking =>
  let release := fun k => forM (fun key => modifyState (onPiLock key disown)) ((keys.drop k).take 1)
  let visit := fun entry => when (entryAddress entry != entryAddress pending) (release entry false)
  let wake := when (!inherits) (wakeOne key)
  let x ← get
  let x ← get
  match found.1.map (Bits.ofBytes 32) with
  modifyState (updateTask i fun t => { t with robustList := head })
  modifyState fun x =>
  pure (Bits.ofBytes 64 (found.1.getD []))
  pure found
  walkRobustList first head visit ROBUST_LIST_LIMIT
  when (!x.validKey key) (demandCopiesStay (.around key.address 4))
  when (entryAddress pending != 0#64) (release pending true)
  when (found.1.isNone && !found.2.mustFault .read a) do
  when (t.robustList != 0#64) (void (releaseRobustList t.tid t.robustList).attempt)
  | .succ left => when (entryAddress entry != head) do
  | .zero => pure ()
  | none => do
  | some first => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Locks that Linux gives up for a thread that ends. An error ends the walk of the robust list. -/
/-- A lock that is `pending` was being taken or given up. -/
/-- An aligned word. One that is not known counts as a fault. -/
/-- An entry is visited even if its link faults. -/
/-- Bit 0 of an entry says that its lock inherits priorities. -/
/-- Mark the owner as dead if it is still thread `id`. The result is the value found. -/
/-- One by one, the locks that inherit priorities lose their owner, which then leaves `ending`. -/
/-- Only the caller's list may be asked for, and only by the number zero. -/
/-- The bytes, if they can be read, and the state. Bytes that may or may not fault must be in a free
/-- The head of the list is three words: the first entry, the distance from an entry to its lock,
/-- The wake at the end of a thread. -/
@[expose] public section
abbrev entryAddress (entry : U64) : U64 := entry &&& ~~~1#64
and the pending entry or zero. -/
def exitRobustList (t : KernelTask) : M Unit :=
def getRobustList (i : Nat) (thread head size : U64) : M Unit := do
def handleFutexDeath (id a : U64) (pending inherits : Bool) : M Unit := do
def loadWord (a : U64) : M U64 := do
def markOwnerDied (id a : U64) (x : State) : M (Bits 32) := do
def probe (a : U64) (size : Nat) (reused : Bool) : M (Option (List Byte) × State) := do
def releasePiLocks (i : Nat) : M Unit := do
def releaseRobustList (id head : U64) : M Unit := do
def setRobustList (i : Nat) (head size : U64) : M Unit := do
def wakeOne (key : FutexKey) : M Unit := do
def walkRobustList (entry head : U64) (visit : U64 → M Unit) : (left : Nat) → M Unit
end X86.User.Linux
module
namespace X86.User.Linux
page, unless `reused`. -/
public import X86User.Linux.Futex
public import X86User.Linux.Mm.Touch
