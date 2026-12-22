






























































    cleanup error
    f a
    fail error
    forM f rest
    inAnyOrder visit (threads.filter (· != j)) left
    let j := threads.getD (← choose (.index (threads.length - 1))) 0
    M (Option q.Reply) :=
    store (a + Bits.ofNat 64 size) [← byte]
    storeEach byte a size
    visit j
  awaitReply q fits ready
  cleanup
  demand (a.field 0 2 == 0)
  fail (← choose (.errno usual others))
  havoc a size
  let _ ← getModifyState f
  let _ ← m
  let comes := (← chance c) && left != 0
  let count := if comes then [(call, left - 1)] else []
  let left := (((← get).task i).retries.lookup call).getD (← choose .retries)
  let result ← c.attempt
  m
  match ← c.attempt with
  match ← c.attempt with
  modifyState (updateTask i fun t => { t with retries := count ++ t.retries.filter (·.1 != call) })
  orFail result
  pin a bytes.length
  pin a size
  pure ()
  pure ()
  pure 0#64
  pure comes
  request (.rmw a f)
  request (.scanNonzero fun used => onMm (f used))
  request (.send q fun x => x)
  request (I := interface) (.receive q (admitIf fits) ready)
  return (← update32 a fun y => (f y.1, y.2)).1
  store a bytes
  store a v.toBytes
  | .error error => do
  | .error error => fail error
  | .error error => pure (negErrno error)
  | .error number => validErrno number
  | .error number => validErrno number
  | .ok _ => false
  | .ok _ => true
  | .ok a => pure a
  | .ok a => pure a
  | .ok v => pure v
  | .succ left => do
  | .succ size => do
  | .zero => pure ()
  | .zero => pure ()
  | [] => pure ()
  | [] => pure []
  | a :: rest => do
  | a :: rest => do return (← f a) :: (← mapM f rest)
  | none => pure ()
  | none => unmodelled
  | some a => pure a
  | some error => fail error
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Arguments and results of calls -/
/-! ## Buffers -/
/-! The monad in which Linux is written. -/
/-- A chance that comes only finitely often in a row. -/
/-- End the call with an error. -/
/-- Fail if the word is an error. -/
/-- If `c` fails, run `cleanup` before passing the failure on. -/
/-- Linux has copied what it read, so those buffers are unpinned. -/
/-- Nothing is claimed unless `ok`. Comments on calls say "must" for this. -/
/-- Pin and read a 32-bit number. -/
/-- Run `cleanup` after `c`, even if it fails. -/
/-- Send a request and wait for a reply that `fits`. Once the state is `ready`, none need come. -/
/-- Store any bytes. -/
/-- Store bytes one by one, from the last. -/
/-- The result is an error number, from -4095 to -1. -/
/-- The result is the old memory. -/
/-- The word at an offset in pinned bytes. -/
/-- The word that the program gets: the result, or the negated error if `c` fails. -/
/-- Visit each in any order. -/
@[expose] public section
@[inline] def when (b : Bool) (m : M Unit) : M Unit := if b then m else pure ()
abbrev askEvenIfDying (q : Request) : M Unit := void (askWorld q (fun _ => true) fun _ => false)
abbrev awaitReply (q : Request) (fits : q.Reply → Bool) (ready : State → Bool) :
abbrev ensuring (c : M α) (cleanup : M Unit) : M α := do
abbrev havocAll (ranges : List Buffer) : M Unit := forM (fun x => havoc x.start x.size) ranges
abbrev M (α : Type) : Type := KernelProg interface State α
abbrev scanMm (f : (used : Nat → Bool) → MmState → MmState) : M Unit :=
def anyBits (width : Nat) : M (Bits width) := choose (.bits width)
def askWorld (q : Request) (fits : q.Reply → Bool) (ready : State → Bool) : M (Option q.Reply) := do
def block (ready : State → Bool) : M Unit := request (.block ready)
def boundedChance (i : Nat) (call : Sysno) (c : Chance) : M Bool := do
def callNumber (u : UserRegs) : Nat := (u.gpr.get .rax).field 0 32
def chance (c : Chance) : M Bool := choose (.chance c)
def change32 (a : U64) (f : Bits 32 → Bits 32) : M (Bits 32) := do
def copyOut (a : U64) (bytes : List Byte) : M Unit := do
def copyOutAny (a : U64) (size : Nat) : M Unit := do
def demand (ok : Bool) : M Unit := if ok then pure () else unmodelled
def drain : M Unit := request .drain
def errnoOf (result : U64) : Errno := (0#64 - result).toNat
def fail (error : Errno) : M α := .exit (.fail error)
def failAmong (usual : Errno) (others : List Errno) : M α := do
def failAny : M α := do fail (← choose .anyErrno)
def failIf (b : Bool) (error : Errno) : M Unit := when b (fail error)
def failIfSome : Option Errno → M Unit
def forM (f : α → M Unit) : List α → M Unit
def getMm : M MmState := do return (← get).mm
def getModifyMm (f : MmState → MmState) : M MmState := do return (← getModifyState (onMm f)).mm
def havoc (a : U64) (size : Nat) : M Unit := storeEach (anyBits 8) a size
def inAnyOrder (visit : Nat → M Unit) (threads : List Nat) : (left : Nat) → M Unit
def isErrno (result : U64) : Bool := 2 ^ 64 - MAX_ERRNO ≤ᵇ result.toNat
def isFailure : OrError α → Bool
def load32 (a : U64) (f : Bits 32 → State → State) : M (Bits 32) := request (.load a f)
def mapM (f : α → M β) : List α → M (List β)
def mayFail (failure : M Unit) : M Unit := do when (← chance .fails) failure
def modifyMm (f : MmState → MmState) : M Unit := modifyState (onMm f)
def modifyState (f : State → State) : M Unit := do
def negErrno (error : Errno) : U64 := 0#64 - Bits.ofNat 64 error
def notify (what : Notice) : M Unit := request (.notify what)
def ofWord (result : U64) : M U64 := if isErrno result then fail (errnoOf result) else pure result
def onFail (c : M α) (cleanup : Errno → M Unit) : M α := do
def orFail : OrError α → M α
def orUnmodelled : Option α → M α
def peek (x : Buffer) : M (Option (List Byte) × State) := request (.peek x)
def pin (a : U64) (size : Nat) : M Unit := request (.pin ⟨a, size, .write⟩)
def pinRead (a : U64) (size : Nat) : M (List Byte) := request (.pinRead ⟨a, size, .read⟩)
def pinReadU32 (a : U64) : M Nat := do return (Bits.ofBytes 32 (← pinRead a 4)).toNat
def returnZero (m : M Unit) : M U64 := do
def store32 (a : U64) (v : Bits 32) : M Unit := do
def storeEach (byte : M Byte) (a : U64) : (size : Nat) → M Unit
def syscallArgs (u : UserRegs) : List U64 := [Gpr.rdi, .rsi, .rdx, .r10, .r8, .r9].map u.gpr.get
def toWord (c : M U64) : M U64 := do
def u64At (bytes : List Byte) (offset : Nat) : U64 := Bits.ofBytes 64 ((bytes.drop offset).take 8)
def unmodelled : M α := .exit .unmodelled
def unpinReads : M Unit := request (.unpin (·.kind == .write))
def update32 (a : U64) (f : Bits 32 × State → Bits 32 × State) : M (Bits 32 × State) :=
def validError : OrError α → Bool
def void (m : M α) : M Unit := do
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Abi.Flags
public import X86User.Linux.Choose
public import X86User.Linux.State
variable {α β : Type}
