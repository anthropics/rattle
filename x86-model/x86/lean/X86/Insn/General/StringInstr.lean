-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Arith.Scalar
public import X86.Sem.Progress

/-! String instructions copy, fill, load or compare one element at RSI and RDI and step those
registers. With a repeat prefix they loop RCX times. A repeated instruction saves its progress
after each batch of elements and is usually fetched again, so interrupts and faults can come
between. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- How one batch runs: its extra elements, the order of its accesses, and whether stores repeat. -/
structure StringBatch where
  ahead : Nat
  order : MoveOrder
  redo : Bool

def StringOp.rep : StringOp → Rep
  | .cmps _ loop | .scas loop => loop
  | .movs _ .once | .stos .once | .lods _ .once => .none
  | .movs _ .counted | .stos .counted | .lods _ .counted => .rep

namespace StringInstr
variable {α : Type}

abbrev single (s : StringInstr) : Bool := s.op.rep == .none

abbrev repeats (s : StringInstr) : Bool := s.op.rep != .none

abbrev storeKind (s : StringInstr) : StoreKind := if s.single then .plain else .string

/-- Pointer register `g` after `k` elements. -/
def pointer (s : StringInstr) (g : Gpr) (k : Nat) : Sem (Bits s.addressSize.bits) := do
  let distance := Bits.ofNat s.addressSize.bits (k * s.size.bytes)
  pure ((← readGpr s.addressSize.size g) + negateIf (← regs).flags.df distance)

def step (s : StringInstr) (g : Gpr) (k : Nat) : Sem Unit := do
  writeGpr s.addressSize.size g (← s.pointer g k)

def source (s : StringInstr) (seg : Seg) (k : Nat) : Sem Loc := do
  locate seg (Bits.zext 64 (← s.pointer .rsi k)) s.size.bytes .read

def target (s : StringInstr) (kind : AccessKind) (k : Nat) : Sem Loc := do
  locate .es (Bits.zext 64 (← s.pointer .rdi k)) s.size.bytes kind

/-- Element 0, and those of the extra elements that precede any failure. -/
def batch (plan : StringBatch) (element : Nat → Sem α) : Sem (List α) := do
  let first := (← detach (element 0)).bind fun a => .ret (some a)
  let later ← Sem.mapM (fun k => detach (element k)) (List.range' 1 plan.ahead)
  let trees := first :: later.map Prog.toOption
  let results ← if plan.order == .inOrder then Sem.mapM lift trees
    else lift (Prog.interleaveAll trees)
  pure ((results.takeWhile Option.isSome).filterMap fun x => x)

/-- Whether a write to `la` would reach `loc`. Finding out may mark the page of `la` dirty. -/
def writesInto (loc : Loc) (la : Bits 64) : Sem Bool := do
  let a ← lift (Prog.toOption (Physical.translate la (← programAccess .write)))
  pure (overlap a.toList loc)

def remaining (s : StringInstr) : Sem Nat := do return (← readGpr s.addressSize.size .rcx).toNat

/-- Whether the byte at a short `distance` from target `k` is among those that the instruction
writes, counting from when it was fetched. -/
def isTarget (s : StringInstr) (k : Nat) (distance : Bits 64) : Sem Bool := do
  let all := (Bits.zext s.addressSize.bits ((← startRegs).gpr.get .rcx)).toNat
  let left := (← s.remaining) - k
  let below := if (← regs).flags.df then left - 1 else all - left
  let bytes := fun count => Bits.ofNat 64 (min 128 (count * s.size.bytes))
  pure (Bits.ult (distance + bytes below) (bytes below + bytes (all - below)))

/-- Whether a repeated copy may store any value, because it also writes one of the source bytes
`loc` through another address or tag, at `twin`, 1 to 63 bytes from the target. -/
def aliased (s : StringInstr) (seg : Seg) (k : Nat) (loc : Loc) : Sem Bool := do
  let src ← linearAddress seg (Bits.zext 64 (← s.pointer .rsi k)) 1 .read
  let dst ← linearAddress .es (Bits.zext 64 (← s.pointer .rdi k)) 1 .write
  let distance := Bits.sext 64 (Bits.slice (dst - src) 0 12)
  let twin := dst - distance
  let apart := Bits.zext 64 ((← s.pointer .rsi k) ^^^ (← s.pointer .rdi k))
  let other := twin != src || ((← regs).ignoresTags && apart >>> 48 != 0#64)
  let near := s.repeats && other && twin != dst && Bits.ult (distance + 63#64) 127#64
  if ← showsIf .aliasedCopyUndefined near then do
    let la := twin + Bits.ofNat 64 (← anyUpTo (loc.length - 1))
    let written := Segmentation.canonical (← regs) la && (← s.isTarget k (la - dst))
    if written then writesInto loc la else pure false
  else pure false

def copySource (s : StringInstr) (seg : Seg) (k : Nat) : Sem Loc := do
  match ← attempt (s.source seg k) with
  | .inr loc => pure loc
  | .inl (.stackFault code) => do
    whenShownIf .repMovsRaisesGp s.repeats (raise (.generalProtection code))
    raise (.stackFault code)
  | .inl e => raise e

/-- Without `repTargetFaultsFirst`, a fault of the target gives way to one of the source. -/
def copyTarget (s : StringInstr) (seg : Seg) (k : Nat) : Sem Loc :=
  beforeFault (s.target .write k) (unlessShown .repTargetFaultsFirst (void (s.copySource seg k)))

def copy (s : StringInstr) (seg : Seg) (k : Nat) : Sem (DataMove s.size.bits) := do
  let locs ← if s.single then locateBoth (s.copySource seg k) (s.target .write k)
    else par (s.copySource seg k) (s.copyTarget seg k)
  if ← s.aliased seg k locs.1 then do pure ⟨.value (← anyBits s.size.bits), locs.2⟩
  else pure ⟨.memory locs.1, locs.2⟩

def fill (s : StringInstr) (k : Nat) : Sem (DataMove s.size.bits) := do
  pure ⟨.value (← readGpr s.size .rax), ← s.target .write k⟩

def atomicity (s : StringInstr) : Sem Atomicity :=
  if s.single || s.size == .b8 then pure .ordinary else atomicUnless .stringElementTears

def loadSource (s : StringInstr) (seg : Seg) (k : Nat) : Sem (Bits s.size.bits) := do
  loadAs (← s.atomicity) s.size.bits (← s.source seg k)

def loadCopied (s : StringInstr) (seg : Seg) (k : Nat) : Sem (Loc × Bits s.size.bits) := do
  let loc ← s.copySource seg k
  pure (loc, ← loadAs (← s.atomicity) s.size.bits loc)

/-- Load the sources before the targets are translated, and again in turn if the two overlap. The
first source is not loaded again unless the batch may be redone. -/
def copyLoaded (s : StringInstr) (plan : StringBatch) (seg : Seg) :
    Sem (List (DataMove s.size.bits)) := do
  let loaded ← batch plan (s.loadCopied seg)
  let targets ← batch plan (s.target .write)
  let again := overlap (loaded.flatMap (·.1)) targets.flatten
  let sources := loaded.zipIdx.map fun x =>
    if again && (plan.redo || x.2 != 0) then MoveSource.memory x.1.1 else .value x.1.2
  pure ((sources.zip targets).map fun x => ⟨x.1, x.2⟩)

def loadTarget (s : StringInstr) (k : Nat) : Sem (Bits s.size.bits) := do
  loadAs (← s.atomicity) s.size.bits (← s.target .read k)

def compare (s : StringInstr) (left : Sem (Bits s.size.bits)) (k : Nat) : Sem Flags := do
  let bytes := s.op.rep == .rep && s.size == .b8
  let fast := s.repeats && s.size == .b8
  let order := if fast then Choice.accessesReorder else .loadsReorder
  let (a, b) ← if ← shows (if bytes then .repeCmpsbChecksRdiFirst else .cmpsChecksRdiFirst) then do
      void (s.target .read k)
      let (b, a) ← inTurnUnder order .laterFaultFirst (s.loadTarget k) left
      pure (a, b)
    else inTurnUnder order .laterFaultFirst left (s.loadTarget k)
  pure (compareFlags a b (← regs).flags)

def sourceBytes {n : Nat} : MoveSource n → Loc
  | .value _ => []
  | .memory loc => loc

/-- RF was set at the start. It always is after a suspension that counted no element. -/
def resumed : Sem Bool := do return (← startRegs).systemFlags.rf

/-- How many trailing moves are done again: none if the batch overwrites its sources, and not
all once the instruction is resumed. -/
def uncounted {n : Nat} (moves : List (DataMove n)) : Sem Nat :=
  if overlap (moves.flatMap fun m => sourceBytes m.src) (moves.flatMap (·.dst)) then pure 0
  else do anyUpTo (if ← resumed then moves.length - 1 else moves.length)

/-- How many trailing moves a reordered batch gives up after a failure: up to a line's worth. -/
