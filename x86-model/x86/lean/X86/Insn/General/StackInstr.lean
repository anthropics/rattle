












    let (low, high) ← stackPair (-16#64) .write
    let (low, high) ← stackPair 0#64 .read
    let (top, next) ← par (load 64 low) (load 64 high)
    let base ← movedStack .narrowPopCarries (Bits.ofNat 64 size.bytes)
    let caller ← readGpr size.size .rbp
    let change := fun (r : Regs) => { r with gpr := r.gpr.set g v }
    let depth := Bits.field level 0 5
    let early ← loadAhead .loadsReorder (outerFrame size.size) (List.range' 1 (depth - 1))
    let early ← loadAhead .loadsReorder word (List.range savedGprs.length)
    let frame := Bits.zext size.bits top
    let outer := early.map (orLoad (outerFrame size.size))
    let own := if depth == 0 then [] else [pure (MoveSource.value frame)]
    let r ← regs
    let skips ← if stackBits (← regs) == 16 then anyBool else shows .popaSkipsSlot
    let slots := (early.zip savedGprs.reverse).map fun x => popSlot size.size (orLoad word x.1) x.2
    let top ← movedStack .narrowStackCarries (-Bits.ofNat 64 size.bytes)
    let v ← gpr g
    let v ← popValue size.bits
    let word := fun i => stackWord size.size (i * size.size.bytes)
    moveStack (-16#64)
    moveStack (Bits.ofNat 64 (savedGprs.length * size.size.bytes))
    moveStack (← frameDistance)
    moveStack 16#64
    persist change
    pure change
    pure id
    pushFrame size.size (pure (.value caller) :: outer ++ own) (Bits.zext 64 frameSize)
    pushWords (savedGprs.map fun g => do return .value (← readGpr size.size g)) (pure ())
    Sem Unit := do
    Sem.forM modifyRegs (← parAllUnder .partOrderFree slots)
    setGpr first top
    setGpr second next
    void (par (store high (← gpr first)) (store low (← gpr second)))
    when (!skips) (void word)
    withRegs { r with gpr := r.gpr.set .rsp base } (writeMem size a v)
    writeGpr size g (Bits.zext size.bits (← word))
    writeGpr size.size .rbp (← popValue size.bits)
    writeGpr size.size .rbp frame
  else copyFrom size.bits loc
  if Bits.field (below - 1#64) 0 (stackBits (← regs)) <ᵇ 33 * size.bytes then pure (.memory loc)
  let a : Address := ⟨.ss, .regs (some .rsp) none, delta, .b64⟩
  let below := Bits.ofNat 64 (i * size.bytes) - (← frameDistance)
  let carries ← if loose then shows carry else pure true
  let last ← stackOffset (-(Bits.ofNat 64 (sources.length * size.bytes) + space))
  let loc ← locate .ss (← stackOffset (-below)) size.bytes .read
  let loose := stackBits (← regs) == 16 && wrapped != old + delta
  let old ← gpr .rsp
  let wrapped := old.splice 0 (Bits.zext 16 (old + delta))
  moveStack (-space)
  par (locateMem a 8 kind) (locateMem (a.plus 8) 8 kind)
  pure (if carries then old + delta else wrapped)
  pushWords sources (void (locate .ss last size.bytes .write))
  requireAligned a 16
  | .enter size frameSize level => do
  | .leave size => do
  | .mem a => do
  | .pop size dst => popInto size.size dst
  | .pop2 first second => do
  | .popa size => do
  | .push _ src => do pushValue (← src.read)
  | .push2 first second => do
  | .pusha size =>
  | .reg r => do writeReg r (← popValue size.bits)
  | .rsp => do
  | g => scratch do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Pushes, pops and stack frames. -/
/-- A memory operand is addressed with RSP already incremented. -/
/-- In the order they are pushed. -/
/-- Push the sources and reserve `space` bytes, whose lowest slot must be writable. -/
/-- The `i`-th frame pointer saved in the caller's frame. It is not loaded early from where
/-- The change from popping `word`, which survives a fault on a later slot. SDM 3A 7.5. The saved
/-- The distance from the stack pointer to the frame pointer. -/
/-- The stack pointer plus `delta`. On a 16-bit stack the sum carries into the upper bits under
/-- Two 64-bit slots at `delta` from an aligned stack pointer, the lower one first. -/
@[expose] public section
`carry`. SDM 3B 25.31.1. -/
def frameDistance : Sem (Bits 64) := do return (← gpr .rbp) - (← gpr .rsp)
def movedStack (carry : Choice) (delta : Bits 64) : Sem (Bits 64) := do
def outerFrame (size : Size) (i : Nat) : Sem (MoveSource size.bits) := do
def popInto (size : Size) : RegMem size → Sem Unit
def popSlot (size : Size) (word : Sem (Bits 64)) : Gpr → Sem (Regs → Regs)
def pushFrame (size : Size) (sources : List (Sem (MoveSource size.bits))) (space : Bits 64) :
def savedGprs : List Gpr := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi]
def StackInstr.run : StackInstr → Sem Unit
def stackPair (delta : Bits 64) (kind : AccessKind) : Sem (Loc × Loc) := do
end X86.Insn
ENTER's own pushes, at most 32, may fall. -/
module
namespace X86.Insn
open Sem
public import X86.Insn.ReadWrite
public import X86.Sem.Stack
public import X86.Syntax.General
stack pointer is ignored. It cannot fault under `popaSkipsSlot`, and need not on a 16-bit stack. -/
