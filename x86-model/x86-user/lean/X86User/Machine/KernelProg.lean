

















      (child : UserRegs) (hold : Option (κ → Bool))
    KernelProg I κ α → KernelProg I κ α
  /-- A call fails with an error number. Nothing is claimed unless `attempt` catches it. -/
  /-- Change four bytes by a locked instruction, and the state. The answer has the old ones. -/
  /-- Change the state by the frames in which the thread sees more than zeros. -/
  /-- Drain, then have these threads drop the code they fetched early from these frames. -/
  /-- Frames below this are copied, each to the frame that is this far above it. -/
  /-- It runs in the model. Otherwise it is part of the world. -/
  /-- Load another program and tell the world. The answer is the registers it starts with. -/
  /-- Load four bytes and change the state, in one step. -/
  /-- Make a child. The answer is as for `spawn`. -/
  /-- Make a request and change the state, in one step. -/
  /-- Nothing is claimed about what happens next. -/
  /-- One atomic store. Pinned bytes may be stored in pieces instead (`KernelStep.copyOut`). -/
  /-- Pin a buffer without reading it. -/
  /-- Pin data that others may write meanwhile, and read it if it is input. -/
  /-- Read a buffer. It is pinned until it is unpinned or the thread leaves the kernel. -/
  /-- Read a few bytes at once, with no pin, if they are within reach and no call may be filling
  /-- Start a thread, asleep until `hold` is true if there is one, and tell the world. The answer is
  /-- The answer is the old state. -/
  /-- The state with the child, given its thread and that distance. -/
  /-- Unpin what is not kept. -/
  /-- Wait for a reply that is admitted, which may change the state. Once the state is `ready` the
  /-- Wait for the thread's stores to reach memory. -/
  /-- Wait until another thread is outside an instruction and its stores have reached memory, as
  /-- Wait until the state is `ready`. -/
  /-- What the world is told, given the thread of a child in the model. -/
  /-- With a status, every thread ends. -/
  admit : (thread shift : Nat) → κ → Option κ
  after interrupting it. -/
  bind := bind
  child.admit thread (child.copied x) x
  copied : κ → Nat
  false if it is not admitted. -/
  inModel : Bool
  notice : (thread : Option Nat) → κ → I.Notice
  notice : Option I.Notice
  pure := .ret
  regs : UserRegs
  state : κ
  status : Option I.Status
  them. The state comes with the answer. -/
  wait is sure to end, perhaps without one. -/
  | .ask q _ => q.ranges
  | .ask q k => .ask q fun a => attempt (k a)
  | .ask q k => do interpret serve (k (← serve q))
  | .ask q k, f => .ask q fun a => bind (k a) f
  | .choose c => I.Answer c
  | .exec _ _ => UserRegs
  | .exit (.fail error) => .ret (.error error)
  | .exit x => .exit x
  | .exit x => .exit x
  | .exit x, _ => .exit x
  | .getModify _ => κ
  | .load _ _ => Bits 32
  | .load a _ => [.word32 a .read]
  | .peek _ => Option (List Byte) × κ
  | .pin _ | .unpin _ | .store _ _ | .drain | .drainOther _ | .flushCode _ | .block _ => Unit
  | .pinRead _ | .pinLoose _ => List Byte
  | .pinRead buffer | .pin buffer | .pinLoose buffer => [buffer]
  | .receive q _ _ => Option (I.Reply q)
  | .ret a => .ret (.ok a)
  | .ret a => .ret a
  | .ret a, f => f a
  | .rmw _ _ => Bits 32 × κ
  | .rmw a _ => [.word32 a .write]
  | .scanNonzero _ | .notify _ | .send _ _ => Unit
  | .spawn _ _ _ _ | .fork _ => Bool
  | .store a bytes => [.forStore a bytes]
  | _ => []
  | _ => []
  | ask (q : KernelReq I κ) (k : q.Ans → KernelProg I κ α)
  | block (ready : κ → Bool)
  | choose (c : I.Choice)
  | drain
  | drainOther (thread : Nat)
  | exec (g : I.Program) (notice : I.Notice)
  | exit (x : KernelExit I κ)
  | fail (error : Nat)
  | flushCode (drops : κ → (thread frame : Nat) → Bool)
  | fork (child : ForkChild I κ)
  | getModify (f : κ → κ)
  | load (a : U64) (f : Bits 32 → κ → κ)
  | notify (what : I.Notice)
  | peek (buffer : Buffer)
  | pin (buffer : Buffer)
  | pinLoose (buffer : Buffer)
  | pinRead (buffer : Buffer)
  | receive (q : I.Request) (admit : I.Reply q → κ → Option κ) (ready : κ → Bool)
  | ret (a : α)
  | rmw (a : U64) (f : Bits 32 × κ → Bits 32 × κ)
  | scanNonzero (f : (used : Nat → Bool) → κ → κ)
  | send (q : I.Request) (f : κ → κ)
  | spawn (notice : (thread : Nat) → I.Notice) (admit : (thread : Nat) → κ → Option κ)
  | store (a : U64) (bytes : List Byte)
  | thread (last : κ → ThreadEnd I κ)
  | unmodelled
  | unpin (kept : Buffer → Bool)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Kernel code denotes a tree of requests, as an instruction does: each request is one step, and
/-- A new process, or a thread that starts in the kernel. -/
/-- Replace each request by a computation. -/
/-- Return an error instead of failing with it. -/
/-- The bytes that a request uses. -/
/-- The bytes the next step uses. -/
/-- The free monad over `KernelReq`, with early exits. -/
/-- The last step of a thread. -/
/-- The requests of a kernel with state `κ`. -/
@[expose] public section
abbrev ForkChild.join (child : ForkChild I κ) (thread : Nat) (x : κ) : Option κ :=
abbrev KernelReq.Ans : KernelReq I κ → Type
def attempt : KernelProg I κ α → KernelProg I κ (OrError α)
def bind : KernelProg I κ α → (α → KernelProg I κ β) → KernelProg I κ β
def interpret (serve : (q : KernelReq I κ) → KernelProg I κ q.Ans) :
def KernelReq.ranges : KernelReq I κ → List Buffer
def ranges : KernelProg I κ UserRegs → List Buffer
end KernelProg
end X86.User
inductive KernelExit (I : Interface) (κ : Type)
inductive KernelProg (I : Interface) (κ α : Type)
inductive KernelReq (I : Interface) (κ : Type)
instance : Monad (KernelProg I κ) where
module
namespace KernelProg
namespace X86.User
other threads run between steps. -/
public import X86.State.Regs
public import X86User.Machine.AddressSpace
structure ForkChild (I : Interface) (κ : Type) where
structure ThreadEnd (I : Interface) (κ : Type) where
variable {I : Interface} {κ α β : Type}
