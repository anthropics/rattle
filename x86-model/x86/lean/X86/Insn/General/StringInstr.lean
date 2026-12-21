
























































      let (b, a) ← inTurnUnder order .laterFaultFirst (s.loadTarget k) left
      pure (a, b)
      s.compare (orLoad (s.loadSource seg) (early.getD k (k, none))) k)
      void (s.target .read k)
    commitProgress
    commitProgress
    else inTurnUnder order .laterFaultFirst left (s.loadTarget k)
    else lift (Prog.interleaveAll trees)
    else par (s.copySource seg k) (s.copyTarget seg k)
    if again && (plan.redo || x.2 != 0) then MoveSource.memory x.1.1 else .value x.1.2
    if written then writesInto loc la else pure false
    let before ← s.writable
    let block := if plan.ahead == 0 then [] else List.range (plan.ahead + 1)
    let early ← loadAhead .accessesReorder (s.loadSource seg) block
    let goesOn := (← shows .repOutlivesCode) && !(← regs).stepsInstructions
    let la := twin + Bits.ofNat 64 (← anyUpTo (loc.length - 1))
    let moves ← if ← shows .accessesReorder then s.copyLoaded plan seg else batch plan (s.copy seg)
    let written := Segmentation.canonical (← regs) la && (← s.isTarget k (la - dst))
    let xs ← batch plan (s.loadSource seg)
    lift last
    match ← attempt (s.target .read 0) with
    mayClearUpper .repClearsUpper .rcx
    next before
    pure (if ← shows .stringStoresReorder then .free else .loadsFree)
    pure xs.length
    raise (.stackFault code)
    s.iterate (← anyUpTo (if goesOn then count - 1 else 0))
    s.iterate more
    s.mayShowOldFlags before
    s.probeLast last
    s.settle (← batch plan fun k =>
    s.storeAll plan moves
    Sem (List (DataMove s.size.bits)) := do
    Sem Nat := do
    Sem.forM (mayClearUpper s.pointerChoice) s.pointers
    Sem.forM (writeGpr s.size .rax) xs
    when (← regs).stepsInstructions (modifyRegs fun r => { r with interruptShadow := .none })
    whenShownIf .repMovsRaisesGp s.repeats (raise (.generalProtection code))
    | .inl e => do raiseIf (before || (← s.writable)) e
    | .inr _ => pure ()
  ahead : Nat
  beforeFault (s.target .write k) (unlessShown .repTargetFaultsFirst (void (s.copySource seg k)))
  else anyUpTo (min (found - 1) (lineBytes / s.size.bytes))
  else do anyUpTo (if ← resumed then moves.length - 1 else moves.length)
  else pure .inOrder
  else pure false
  else pure ⟨.memory locs.1, locs.2⟩
  if overlap (moves.flatMap fun m => sourceBytes m.src) (moves.flatMap (·.dst)) then pure 0
  if plan.order == .inOrder || plan.ahead <ᵇ found then pure 0
  if s.single then do s.advance (← s.elements ⟨0, .inOrder, false⟩) else s.repeated
  if s.single || s.size == .b8 then pure .ordinary else atomicUnless .stringElementTears
  if ← s.aliased seg k locs.1 then do pure ⟨.value (← anyBits s.size.bits), locs.2⟩
  if ← shows .stringLoadsReorder then do
  if ← showsIf .aliasedCopyUndefined near then do
  let (a, b) ← if ← shows (if bytes then .repeCmpsbChecksRdiFirst else .cmpsChecksRdiFirst) then do
  let a ← lift (Prog.toOption (Physical.translate la (← programAccess .write)))
  let again := overlap (loaded.flatMap (·.1)) targets.flatten
  let all := (Bits.zext s.addressSize.bits ((← startRegs).gpr.get .rcx)).toNat
  let apart := Bits.zext 64 ((← s.pointer .rsi k) ^^^ (← s.pointer .rdi k))
  let before := (← regs).flags
  let below := if (← regs).flags.df then left - 1 else all - left
  let block ← if stepping then pure 1 else s.blockSize
  let bytes := fun count => Bits.ofNat 64 (min 128 (count * s.size.bytes))
  let bytes := s.op.rep == .rep && s.size == .b8
  let count := fun (r : Regs) => Bits.zext s.addressSize.bits (r.gpr.get .rcx)
  let count ← s.remaining
  let count ← s.remaining
  let d := if (← regs).stepsInstructions then Choice.stepShowsOldFlags else .suspendShowsOldFlags
  let distance := Bits.ofNat s.addressSize.bits (k * s.size.bytes)
  let distance := Bits.sext 64 (Bits.slice (dst - src) 0 12)
  let done ← s.elements (← s.choosePlan count)
  let dst ← linearAddress .es (Bits.zext 64 (← s.pointer .rdi k)) 1 .write
  let fast := s.repeats && s.size == .b8
  let first := (← detach (element 0)).bind fun a => .ret (some a)
  let last ← detach (s.recheck (done - 1))
  let later ← Sem.mapM (fun k => detach (element k)) (List.range' 1 plan.ahead)
  let left := (← s.remaining) - k
  let loaded ← batch plan (s.loadCopied seg)
  let loc ← s.copySource seg k
  let locs ← if s.single then locateBoth (s.copySource seg k) (s.target .write k)
  let low := Bits.zext 64 (← readGpr .b32 g)
  let most := if order != .inOrder || redo then count else min count block
  let moves := found.take (found.length - (← s.abandoned plan found.length))
  let near := s.repeats && other && twin != dst && Bits.ult (distance + 63#64) 127#64
  let order := if fast then Choice.accessesReorder else .loadsReorder
  let order ← if stepping then pure .inOrder else chooseOrder
  let other := twin != src || ((← regs).ignoresTags && apart >>> 48 != 0#64)
  let over := done == count || stopped
  let redo ← if stepping then pure false else s.showsIfStoring .repeatedStores
  let redone ← if plan.redo then uncounted moves else pure 0
  let results ← if plan.order == .inOrder then Sem.mapM lift trees
  let sources := loaded.zipIdx.map fun x =>
  let src ← linearAddress seg (Bits.zext 64 (← s.pointer .rsi k)) 1 .read
  let stepping := (← regs).stepsInstructions
  let stopped := s.compares && !s.continues (← regs).flags
  let targets ← batch plan (s.target .write)
  let trees := first :: later.map Prog.toOption
  let twin := dst - distance
  let used := results.take ((results.takeWhile s.continues).length + 1)
  loadAs (← s.atomicity) s.size.bits (← s.source seg k)
  loadAs (← s.atomicity) s.size.bits (← s.target .read k)
  locate .es (Bits.zext 64 (← s.pointer .rdi k)) s.size.bytes kind
  locate seg (Bits.zext 64 (← s.pointer .rsi k)) s.size.bytes .read
  match s.op with
  match s.op with
  match s.op with
  match s.op with
  match s.op with
  match s.op with
  match s.op with
  match ← attempt (s.source seg k) with
  order : MoveOrder
  pure ((results.takeWhile Option.isSome).filterMap fun x => x)
  pure ((sources.zip targets).map fun x => ⟨x.1, x.2⟩)
  pure ((← readGpr s.addressSize.size g) + negateIf (← regs).flags.df distance)
  pure (Bits.ult (distance + bytes below) (bytes below + bytes (all - below)))
  pure (compareFlags a b (← regs).flags)
  pure (count (← regs) == count (← startRegs))
  pure (loc, ← loadAs (← s.atomicity) s.size.bits loc)
  pure (moves.length - redone)
  pure (overlap a.toList loc)
  pure used.length
  pure ⟨.value (← readGpr s.size .rax), ← s.target .write k⟩
  pure ⟨← anyUpTo (most - 1), order, redo⟩
  redo : Bool
  return (← attempt (s.target .write 0)).getRight?.isSome
  s.advance done
  s.mayShowOldFlags before
  s.probeNext
  Sem.forM (fun f => setFlags fun _ => f) used
  suspendInstruction
  transfer (← s.atomicity) s.storeKind plan.order moves
  when (!over) do
  when (count != 0) do
  when (s.addressSize == .b32) do
  when (← s.showsIfStoring .repProbesTarget) do
  when (← s.showsIfStoring .repProbesTarget) do
  when (← s.stalled) setResumeFlag
  when over (fence (.buffered .endString))
  whenShownIf d (low != (← gpr g)) (persist fun r => { r with gpr := r.gpr.set g low })
  whenShownIf d s.compares (setFlags fun _ => before)
  writeGpr s.addressSize.size .rcx (Bits.ofNat s.addressSize.bits (count - done))
  writeGpr s.addressSize.size g (← s.pointer g k)
  | .cmps _ _ => do pure (if ← showsIf .accessesReorder (s.size == .b8) then lineBytes else 1)
  | .cmps _ _ | .scas _ => true
  | .cmps _ loop | .scas loop => loop
  | .cmps seg _ => do
  | .inl (.stackFault code) => do
  | .inl e => raise e
  | .inr loc => pure loc
  | .lods _ _ => [.rsi]
  | .lods _ _ | .cmps _ _ | .scas _ => .repLoadClearsUpper
  | .lods _ _ | .cmps _ _ | .scas _ => pure false
  | .lods seg _ => do
  | .memory loc => loc
  | .movs _ .counted | .stos .counted | .lods _ .counted => .rep
  | .movs _ .once | .stos .once | .lods _ .once => .none
  | .movs _ _ | .cmps _ _ => [.rsi, .rdi]
  | .movs _ _ | .stos _ => .repClearsUpper
  | .movs _ _ | .stos _ => shows d
  | .movs _ _ | .stos _ | .lods _ _ => false
  | .movs seg _ => do
  | .movs seg _ => void (par (s.source seg k) (s.target .write k))
  | .scas _ => do s.settle (← batch plan (s.compare (readGpr s.size .rax)))
  | .stos _ => do s.storeAll plan (← batch plan s.fill)
  | .stos _ | .scas _ => [.rdi]
  | .succ more => s.runBatch fun before => do
  | .value _ => []
  | .zero => s.runBatch s.suspend
  | _ => pure 1
  | _ => void (s.target .write k)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! String instructions copy, fill, load or compare one element at RSI and RDI and step those
/-- A fault here finds the element already counted. -/
/-- A single step does one element. -/
/-- A single step that STI or a load of SS delayed is not delayed again. -/
/-- An interrupt or fault may see the flags from before a comparison. SDM 2B REPE. -/
/-- CMPSB may load a line's worth of its source before its target. -/
/-- Element 0, and those of the extra elements that precede any failure. -/
/-- Faults only if the page is writable just before or after. -/
/-- How many trailing moves a reordered batch gives up after a failure: up to a line's worth. -/
/-- How many trailing moves are done again: none if the batch overwrites its sources, and not
/-- How one batch runs: its extra elements, the order of its accesses, and whether stores repeat. -/
/-- Load the sources before the targets are translated, and again in turn if the two overlap. The
/-- No element has been counted since the instruction was fetched. -/
/-- One batch, and up to `more` others before the instruction is fetched again. -/
/-- One batch, then `next` if the repetition is not over. -/
/-- Pointer register `g` after `k` elements. -/
/-- Process a batch; returns how many elements were done. -/
/-- RF was set at the start. It always is after a suspension that counted no element. -/
/-- The upper half may be cleared even if no element completes. -/
/-- Use the comparisons up to the first that ends the loop. -/
/-- Whether a repeated copy may store any value, because it also writes one of the source bytes
/-- Whether a write to `la` would reach `loc`. Finding out may mark the page of `la` dirty. -/
/-- Whether the byte at a short `distance` from target `k` is among those that the instruction
/-- Without `repTargetFaultsFirst`, a fault of the target gives way to one of the source. -/
@[expose] public section
`loc` through another address or tag, at `twin`, 1 to 63 bytes from the target. -/
abbrev repeats (s : StringInstr) : Bool := s.op.rep != .none
abbrev single (s : StringInstr) : Bool := s.op.rep == .none
abbrev storeKind (s : StringInstr) : StoreKind := if s.single then .plain else .string
after each batch of elements and is usually fetched again, so interrupts and faults can come
all once the instruction is resumed. -/
between. -/
def abandoned (s : StringInstr) (plan : StringBatch) (found : Nat) : Sem Nat :=
def advance (s : StringInstr) (k : Nat) : Sem Unit := Sem.forM (fun g => s.step g k) s.pointers
def aliased (s : StringInstr) (seg : Seg) (k : Nat) (loc : Loc) : Sem Bool := do
def atomicity (s : StringInstr) : Sem Atomicity :=
def batch (plan : StringBatch) (element : Nat → Sem α) : Sem (List α) := do
def blockSize (s : StringInstr) : Sem Nat :=
def chooseOrder : Sem MoveOrder := do
def choosePlan (s : StringInstr) (count : Nat) : Sem StringBatch := do
def compare (s : StringInstr) (left : Sem (Bits s.size.bits)) (k : Nat) : Sem Flags := do
def compares (s : StringInstr) : Bool :=
def continues (s : StringInstr) (f : Flags) : Bool := f.zf == (s.op.rep == .rep)
def copy (s : StringInstr) (seg : Seg) (k : Nat) : Sem (DataMove s.size.bits) := do
def copyLoaded (s : StringInstr) (plan : StringBatch) (seg : Seg) :
def copySource (s : StringInstr) (seg : Seg) (k : Nat) : Sem Loc := do
def copyTarget (s : StringInstr) (seg : Seg) (k : Nat) : Sem Loc :=
def elements (s : StringInstr) (plan : StringBatch) : Sem Nat :=
def fill (s : StringInstr) (k : Nat) : Sem (DataMove s.size.bits) := do
def isTarget (s : StringInstr) (k : Nat) (distance : Bits 64) : Sem Bool := do
def iterate (s : StringInstr) : (more : Nat) → Sem Unit
def loadCopied (s : StringInstr) (seg : Seg) (k : Nat) : Sem (Loc × Bits s.size.bits) := do
def loadSource (s : StringInstr) (seg : Seg) (k : Nat) : Sem (Bits s.size.bits) := do
def loadTarget (s : StringInstr) (k : Nat) : Sem (Bits s.size.bits) := do
def mayClearUpper (d : Choice) (g : Gpr) : Sem Unit := do
def mayShowOldFlags (s : StringInstr) (before : Flags) : Sem Unit := do
def pointer (s : StringInstr) (g : Gpr) (k : Nat) : Sem (Bits s.addressSize.bits) := do
def pointerChoice (s : StringInstr) : Choice :=
def pointers (s : StringInstr) : List Gpr :=
def probeLast (s : StringInstr) (last : Prog Unit) : Sem Unit := do
def probeNext (s : StringInstr) : Sem Unit := do
def recheck (s : StringInstr) (k : Nat) : Sem Unit :=
def remaining (s : StringInstr) : Sem Nat := do return (← readGpr s.addressSize.size .rcx).toNat
def repeated (s : StringInstr) : Sem Unit := do
def resumed : Sem Bool := do return (← startRegs).systemFlags.rf
def run (s : StringInstr) : Sem Unit :=
def runBatch (s : StringInstr) (next : (before : Flags) → Sem Unit) : Sem Unit := do
def settle (s : StringInstr) (results : List Flags) : Sem Nat := do
def showsIfStoring (s : StringInstr) (d : Choice) : Sem Bool :=
def source (s : StringInstr) (seg : Seg) (k : Nat) : Sem Loc := do
def sourceBytes {n : Nat} : MoveSource n → Loc
def stalled (s : StringInstr) : Sem Bool := do
def step (s : StringInstr) (g : Gpr) (k : Nat) : Sem Unit := do
def storeAll (s : StringInstr) (plan : StringBatch) (found : List (DataMove s.size.bits)) :
def StringOp.rep : StringOp → Rep
def suspend (s : StringInstr) (before : Flags) : Sem Unit := do
def target (s : StringInstr) (kind : AccessKind) (k : Nat) : Sem Loc := do
def uncounted {n : Nat} (moves : List (DataMove n)) : Sem Nat :=
def writable (s : StringInstr) : Sem Bool := do
def writesInto (loc : Loc) (la : Bits 64) : Sem Bool := do
end StringInstr
end X86.Insn
first source is not loaded again unless the batch may be redone. -/
module
namespace StringInstr
namespace X86.Insn
open Sem
public import X86.Arith.Scalar
public import X86.Insn.ReadWrite
public import X86.Sem.Progress
registers. With a repeat prefix they loop RCX times. A repeated instruction saves its progress
structure StringBatch where
variable {α : Type}
writes, counting from when it was fetched. -/
