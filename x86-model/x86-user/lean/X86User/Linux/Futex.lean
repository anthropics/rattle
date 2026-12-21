-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal
public import X86User.Linux.Mm.Stack

/-! Waiting on an address, and waking those who wait. -/

@[expose] public section
namespace X86.User.Linux

variable {α : Type}

abbrev FutexKey.malformed (key : FutexKey) : Bool := key.mask == 0#32 || key.address.field 0 2 != 0

/-- A key that is not private to the process and matches any bitset. -/
abbrev FutexKey.shared (a : U64) : FutexKey := ⟨a, false, FUTEX_BITSET_MATCH_ANY⟩

def State.queued (x : State) (i : Nat) : Bool := x.futexQueue.any (·.1 == i)

def unqueue (threads : List Nat) (x : State) : State :=
  { x with futexQueue := x.futexQueue.filter fun y => !threads.contains y.1 }

/-- A wait that was not woken fails if it is `late`, or for a signal that may be gone. -/
def finishWait (i : Nat) (code : Errno) (late : Bool) : M Unit := do
  let x ← getModifyState (unqueue [i])
  failIf (x.queued i && late) ETIMEDOUT
  when (x.queued i && (x.signalPending i || x.spuriouslyWoken.contains i)) (failInterrupted i code)

def wakesSpuriously (i : Nat) : M Bool := do
  if (← get).spuriouslyWoken.contains i then chance .spuriousWake else pure false

/-- Wait for `ready`, a signal or the limit, unless woken for nothing. True if the time is up. -/
def sleepUntil (i : Nat) (time : Option TimeLimit) (ready : State → Bool) : M Bool := do
  let over := fun x => ready x || x.signalPending i
  if ← wakesSpuriously i then pure false
  else
    match time with
    | none => do block over; pure false
    | some d => waitWithTimeout d over

/-- The file and offset, for a shared key in a shared mapping. -/
def State.futexFile (x : State) (key : FutexKey) : Option (U64 × Nat) :=
  if key.isPrivate then none else (x.space.lookup .read key.address.toNat).bind x.fileOffsetAt

/-- A private key is only an aligned user address. A shared one also names a shared mapping, or
writable memory. -/
def State.validKey (x : State) (key : FutexKey) : Bool :=
  let a := key.address.toNat
  a % 4 == 0 && if key.isPrivate then x.isUserAddress key.address
    else (x.space.lookup .write a).isSome || (x.futexFile key).isSome

/-- Only this address space can use it. -/
def State.isInternalFutex (x : State) (key : FutexKey) : Bool :=
  x.validKey key && (x.futexFile key).isNone

/-- Other processes may use it, so the world keeps the queue. -/
def State.isExternalFutex (x : State) (key : FutexKey) : Bool :=
  x.validKey key && (x.futexFile key).isSome

/-- A key that is not internal is undefined. -/
def checkFutexKey (key : FutexKey) : M Unit := do
  failIf key.malformed EINVAL
  demand ((← get).isInternalFutex key)

/-- For a call that reads the word. A key that is not internal must be in read-only memory with no
file, which has no shared keys, and the call fails. -/
def checkWaitKey (key : FutexKey) : M Unit := do
  failIf key.malformed EINVAL
  let x ← get
  when (x.mustFault .read key.address) do
    growToRefused x.mm [.word32 key.address .read]
    fail EFAULT
  when (!x.isInternalFutex key) do
    demand (x.mustFault .write key.address && x.anonymousAt (pageOf key.address))
    fail EFAULT

def enqueueIfEqual (i : Nat) (key : FutexKey) (expected : Bits 32) : M Unit := do
  drain
  let found ← load32 key.address fun v x =>
    if v == expected then { x with futexQueue := x.futexQueue ++ [(i, key)] } else x
  failIf (found != expected) EAGAIN

/-- A thread that has not been woken may leave its queue. Unless `mayEnd` then ends the wait, it
looks the first key up again and joins its queue. -/
def retryWait (i : Nat) (key : FutexKey) (expected : Bits 32) (mayEnd : M Unit) :
    (times : Nat) → M Unit
  | .zero => pure ()
  | .succ times => do
    when (← chance .futexRetry) do
      let x ← getModifyState (unqueue [i])
      when (x.queued i) do
        demand (x.isInternalFutex key)
        mayEnd
        checkWaitKey key
        enqueueIfEqual i key expected
        retryWait i key expected mayEnd times

def joinQueue (i : Nat) (key : FutexKey) (expected : Bits 32) (mayEnd : M Unit) : M Unit := do
  checkWaitKey key
  let times ← choose .retries
  enqueueIfEqual i key expected
  retryWait i key expected mayEnd times

/-- The time may be up, which shows as a reply alone. -/
def mayTimeOut (d : TimeLimit) : M Unit := do
  let late ← awaitReply d.request (fun _ => true) fun _ => true
  failIf late.isSome ETIMEDOUT

/-- Between two attempts the time may be up, or a signal may give `code`. -/
def mayEndWait (i : Nat) (time : Option TimeLimit) (code : Errno) : M Unit := do
  forM mayTimeOut time.toList
  mayBeInterrupted i (fun x => x) code

def futexWait (i : Nat) (key : FutexKey) (expected : Bits 32) (time : Option TimeLimit) :
    M Unit := do
  let code := if time.isSome then ERESTART_RESTARTBLOCK else ERESTARTSYS
  joinQueue i key expected (mayEndWait i time code)
  finishWait i code (← sleepUntil i time (!·.queued i))

def FutexKey.overlaps (a b : FutexKey) : Bool :=
  a.address == b.address && a.isPrivate == b.isPrivate && a.mask &&& b.mask != 0#32

def State.piLock (x : State) (key : FutexKey) : Option PiLock :=
  x.piLocks.find? (·.key.overlaps key)

/-- The first `count` waiters: those in `wakeFirst`, then the oldest. -/
def State.selectWaiters (x : State) (key : FutexKey) (count : Nat) : List Nat :=
  let waiting := (x.futexQueue.filter (·.2.overlaps key)).map (·.1)
  let order := x.wakeFirst.filter waiting.contains ++ waiting.filter (!x.wakeFirst.contains ·)
  if x.isInternalFutex key then order.take count else []

abbrev State.hasWaiters (x : State) (key : FutexKey) : Bool := x.futexQueue.any (·.2.overlaps key)

def State.queuedAt (x : State) (i : Nat) (key : FutexKey) : Bool :=
  x.futexQueue.any fun y => y.1 == i && y.2.overlaps key

def unqueueAt (key : FutexKey) (threads : List Nat) (x : State) : State :=
  { x with futexQueue := x.futexQueue.filter fun y => !(threads.contains y.1 && y.2.overlaps key) }

def waiterCount (x : State) (key : FutexKey) (most : Nat) : U64 :=
  Bits.ofNat 64 (x.selectWaiters key most).length

/-- Those who are queued for a lock that inherits priorities cannot be woken. -/
def wakeWaiters (key : FutexKey) (count : Nat) : M U64 := do
  drain
  let x ← getModifyState fun y => unqueueAt key (y.selectWaiters key count) y
  when (x.piLock key).isSome do
    demand (x.selectWaiters key count).isEmpty
    fail EINVAL
  pure (waiterCount x key count)

/-- Linux looks for a word that is not promised, and may not find it. -/
def lookUpLate (a : U64) : M Unit := do
  demandCopiesStay (.around a 4)
  failIf (!(← chance .countsAsMapped)) EFAULT

/-- A wake may come after the word was freed, and may then fail. If the page may come from a file
when Linux looks it up again, or a call is removing it, the wake may go to the queue of a file. -/
def wakeLate (key : FutexKey) (count : Nat) : M U64 := do
  lookUpLate key.address
  let x ← getMm
  let p := PageRange.around key.address 4
  let fromFile := x.mapsAny p x.isImmovable || !x.remapping.all (·.2.disjoint p)
  if (← chance .wakeFindsFile) && !key.isPrivate && fromFile then
    drain
    mayFail (fail EINVAL)
    return Bits.ofNat 64 (← choose (.upTo count))
  else wakeWaiters key count

/-- No thread may wait on a word that was freed. -/
def futexWake (key : FutexKey) (count : Nat) : M U64 := do
  let most := if 0 <ᵇ count && count <ᵇ 2 ^ 31 then count else 1
  failIf key.malformed EINVAL
  let x ← get
  if x.isInternalFutex key then wakeWaiters key most
  else
    demand (!x.hasWaiters key)
    wakeLate key most

def futexChanges (v : Bits 32) : List (Nat × (Bits 32 → Bits 32)) :=
  [(FUTEX_OP_SET, fun _ => v), (FUTEX_OP_ADD, (· + v)), (FUTEX_OP_OR, (· ||| v)),
   (FUTEX_OP_ANDN, (· &&& ~~~v)), (FUTEX_OP_XOR, (· ^^^ v))]

def futexTests (v : Bits 32) : List (Nat × (Bits 32 → Bool)) :=
  [(FUTEX_OP_CMP_EQ, (· == v)), (FUTEX_OP_CMP_NE, (· != v)), (FUTEX_OP_CMP_LT, (·.slt v)),
   (FUTEX_OP_CMP_LE, (·.sle v)), (FUTEX_OP_CMP_GT, v.slt), (FUTEX_OP_CMP_GE, v.sle)]

/-- Change the word at `to`, wake, and wake there too if the old word passes the test. The stack
does not grow to that word, so it is checked as a shared key. A change that keeps every value only
reads. It may come after the word was freed, if no thread waits on either word, and may then
fail. -/
def futexWakeOp (key : FutexKey) (to : U64) (count more : Nat) (code : Bits 32) : M U64 := do
  let given := (code.slice 12 12).sext 32
  let v := if code.msb then 1#32 <<< given.field 0 5 else given
  let change ← orUnmodelled ((futexChanges v).lookup (code.field 28 3))
  let test ← orUnmodelled ((futexTests ((code.slice 0 12).sext 32)).lookup (code.field 24 4))
  let other := { key with address := to }
  let keeps := key.isPrivate && v == 0#32 && code.field 28 3 != FUTEX_OP_SET
  checkFutexKey key
  checkFutexKey { other with isPrivate := keeps }
  drain
  let found ← peek (.word32 to .read)
  let writable := found.2.isInternalFutex { other with isPrivate := false }
  let idle := fun word => !found.2.hasWaiters word && (found.2.piLock word).isNone
  if keeps && idle other && (writable || idle key) then
    when (!writable) (lookUpLate to)
    futexWake key count
  else
    demand writable
    let old ← (if keeps then orUnmodelled (found.1.map (Bits.ofBytes 32))
      else change32 to change)
    let woken ← futexWake key count
    if test old then pure (woken + (← futexWake other more)) else pure woken

/-- `ahead` says how many of the new waiters go just before a thread at `to`. The rest go last. -/
def mergeWaiters (to : FutexKey) (ahead : List (Nat × Nat)) (new : List (Nat × FutexKey)) :
    List (Nat × FutexKey) → List (Nat × FutexKey)
  | [] => new
  | y :: rest =>
    let count := if y.2.overlaps to then (ahead.lookup y.1).getD 0 else 0
    new.take count ++ y :: mergeWaiters to ahead (new.drop count) rest

/-- Wake the first waiters, and move the next ones to `to`. -/
def wakeAndMove (key : FutexKey) (to : U64) (woken moved : Nat) (ahead : List (Nat × Nat))
    (x : State) : State :=
  let left := unqueue (x.selectWaiters key woken) x
  let threads := left.selectWaiters key moved
  let new := (left.futexQueue.filter (threads.contains ·.1)).map fun y =>
    (y.1, { y.2 with address := to })
  let rest := (unqueue threads left).futexQueue
  { x with futexQueue := mergeWaiters { key with address := to } ahead new rest }

/-- No waiter at `key` may wait on several words, or for a `PiLock`. If both words share a queue in
Linux, those moved may stand anywhere among those at `to`. -/
def prepareRequeue (key : FutexKey) (to : U64) (woken moved : Nat) : M (List (Nat × Nat)) := do
  failIf (2 ^ 31 ≤ᵇ max woken moved) EINVAL
  checkFutexKey key
  checkFutexKey { key with address := to }
  drain
  let x ← get
  demand ((x.piLock key).isNone && !x.waitingOnMany.any (x.queuedAt · key))
  let taken := x.selectWaiters key (woken + moved)
  mapM (fun y => do return (y.1, ← choose (.upTo taken.length)))
    ((unqueue taken x).futexQueue.filter (·.2.address == to))

def futexRequeue (key : FutexKey) (to : U64) (woken moved : Nat) : M U64 := do
  let ahead ← prepareRequeue key to woken moved
  return waiterCount (← getModifyState (wakeAndMove key to woken moved ahead)) key (woken + moved)

/-- Only if the word is as expected. The number reported is left open. -/
def futexCmpRequeue (expected : Bits 32) (key : FutexKey) (to : U64) (woken moved : Nat) :
    M U64 := do
  let ahead ← prepareRequeue key to woken moved
  checkWaitKey key
  let found ← load32 key.address fun v x =>
    if v == expected then wakeAndMove key to woken moved ahead x else x
  let reported ← choose (.upTo (woken + moved))
  failIf (found != expected) EAGAIN
  pure (Bits.ofNat 64 reported)

/-! ## Repeated attempts -/

/-- All attempts but the last may end early. One that joined all its queues may end the call. -/
def retryEarly (attempt : Bool → (Bool → M α) → M α) (mayEnd : M Unit) : (times : Nat) → M α
  | .zero => attempt false fun _ => unmodelled
  | .succ times => do
    attempt (← chance .futexRetry) fun waited => do
      when waited mayEnd
      retryEarly attempt mayEnd times

/-- `attempt` gets the way to wait, which tells whether the time is up. A signal gives `code`. -/
def retryWaiting (i : Nat) (code : Errno)
    (attempt : ((State → Bool) → M Bool) → Bool → (Bool → M α) → M α)
    (time : Option TimeLimit) : M α := do
  retryEarly (attempt (sleepUntil i time)) (mayEndWait i time code) (← choose .retries)
