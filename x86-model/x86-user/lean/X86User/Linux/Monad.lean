-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Flags
public import X86User.Linux.Choose
public import X86User.Linux.State

/-! The monad in which Linux is written. -/

@[expose] public section
namespace X86.User.Linux
variable {α β : Type}

abbrev M (α : Type) : Type := KernelProg interface State α

def chance (c : Chance) : M Bool := choose (.chance c)

def anyBits (width : Nat) : M (Bits width) := choose (.bits width)

def modifyState (f : State → State) : M Unit := do
  let _ ← getModifyState f
  pure ()

/-- The result is the old memory. -/
def getModifyMm (f : MmState → MmState) : M MmState := do return (← getModifyState (onMm f)).mm

def getMm : M MmState := do return (← get).mm

def modifyMm (f : MmState → MmState) : M Unit := modifyState (onMm f)

def pinRead (a : U64) (size : Nat) : M (List Byte) := request (.pinRead ⟨a, size, .read⟩)

def pin (a : U64) (size : Nat) : M Unit := request (.pin ⟨a, size, .write⟩)

/-- Linux has copied what it read, so those buffers are unpinned. -/
def unpinReads : M Unit := request (.unpin (·.kind == .write))

def peek (x : Buffer) : M (Option (List Byte) × State) := request (.peek x)

def load32 (a : U64) (f : Bits 32 → State → State) : M (Bits 32) := request (.load a f)

def update32 (a : U64) (f : Bits 32 × State → Bits 32 × State) : M (Bits 32 × State) :=
  request (.rmw a f)

def change32 (a : U64) (f : Bits 32 → Bits 32) : M (Bits 32) := do
  return (← update32 a fun y => (f y.1, y.2)).1

def drain : M Unit := request .drain

def block (ready : State → Bool) : M Unit := request (.block ready)

def notify (what : Notice) : M Unit := request (.notify what)

abbrev awaitReply (q : Request) (fits : q.Reply → Bool) (ready : State → Bool) :
    M (Option q.Reply) :=
  request (I := interface) (.receive q (admitIf fits) ready)

/-- Send a request and wait for a reply that `fits`. Once the state is `ready`, none need come. -/
def askWorld (q : Request) (fits : q.Reply → Bool) (ready : State → Bool) : M (Option q.Reply) := do
  request (.send q fun x => x)
  awaitReply q fits ready

def unmodelled : M α := .exit .unmodelled

/-- Nothing is claimed unless `ok`. Comments on calls say "must" for this. -/
def demand (ok : Bool) : M Unit := if ok then pure () else unmodelled

def orUnmodelled : Option α → M α
  | none => unmodelled
  | some a => pure a

@[inline] def when (b : Bool) (m : M Unit) : M Unit := if b then m else pure ()

def void (m : M α) : M Unit := do
  let _ ← m
  pure ()

abbrev askEvenIfDying (q : Request) : M Unit := void (askWorld q (fun _ => true) fun _ => false)

abbrev scanMm (f : (used : Nat → Bool) → MmState → MmState) : M Unit :=
  request (.scanNonzero fun used => onMm (f used))

def forM (f : α → M Unit) : List α → M Unit
  | [] => pure ()
  | a :: rest => do
    f a
    forM f rest

/-- Visit each in any order. -/
def inAnyOrder (visit : Nat → M Unit) (threads : List Nat) : (left : Nat) → M Unit
  | .zero => pure ()
  | .succ left => do
    let j := threads.getD (← choose (.index (threads.length - 1))) 0
    visit j
    inAnyOrder visit (threads.filter (· != j)) left

def mapM (f : α → M β) : List α → M (List β)
  | [] => pure []
  | a :: rest => do return (← f a) :: (← mapM f rest)

/-! ## Arguments and results of calls -/

def callNumber (u : UserRegs) : Nat := (u.gpr.get .rax).field 0 32

