-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Syntax.General
public import X86.Sem.Stack

/-! Pushes, pops and stack frames. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- The stack pointer plus `delta`. On a 16-bit stack the sum carries into the upper bits under
`carry`. SDM 3B 25.31.1. -/
def movedStack (carry : Choice) (delta : Bits 64) : Sem (Bits 64) := do
  let old ← gpr .rsp
  let wrapped := old.splice 0 (Bits.zext 16 (old + delta))
  let loose := stackBits (← regs) == 16 && wrapped != old + delta
  let carries ← if loose then shows carry else pure true
  pure (if carries then old + delta else wrapped)

/-- A memory operand is addressed with RSP already incremented. -/
def popInto (size : Size) : RegMem size → Sem Unit
  | .reg r => do writeReg r (← popValue size.bits)
  | .mem a => do
    let base ← movedStack .narrowPopCarries (Bits.ofNat 64 size.bytes)
    let v ← popValue size.bits
    let r ← regs
    withRegs { r with gpr := r.gpr.set .rsp base } (writeMem size a v)

/-- Two 64-bit slots at `delta` from an aligned stack pointer, the lower one first. -/
def stackPair (delta : Bits 64) (kind : AccessKind) : Sem (Loc × Loc) := do
  let a : Address := ⟨.ss, .regs (some .rsp) none, delta, .b64⟩
  requireAligned a 16
  par (locateMem a 8 kind) (locateMem (a.plus 8) 8 kind)

/-- In the order they are pushed. -/
def savedGprs : List Gpr := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi]

/-- The change from popping `word`, which survives a fault on a later slot. SDM 3A 7.5. The saved
stack pointer is ignored. It cannot fault under `popaSkipsSlot`, and need not on a 16-bit stack. -/
def popSlot (size : Size) (word : Sem (Bits 64)) : Gpr → Sem (Regs → Regs)
  | .rsp => do
    let skips ← if stackBits (← regs) == 16 then anyBool else shows .popaSkipsSlot
    when (!skips) (void word)
    pure id
  | g => scratch do
    writeGpr size g (Bits.zext size.bits (← word))
    let v ← gpr g
    let change := fun (r : Regs) => { r with gpr := r.gpr.set g v }
    persist change
    pure change

