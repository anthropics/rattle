











    let old ← readMmx dst
    OrMmx α → Sem Unit
    persist resetTop
    void m
    writeMmx dst (f 64 old old (← src.read))
    { r with x87.reg := r.x87.reg.set m.number (Bits.allOnes 16 ++ x) }
  let moved := (← regs).x87.status.top != (← startRegs).x87.status.top
  let r ← regs
  m
  modifyRegs enterMmx
  modifyRegs fun r =>
  nmIf r.cr0.ts
  resetTop { r with x87.inUse := Table.const true }
  udIf r.cr0.em
  whenShownIf .errorSignalFree (r.x87.pending && !r.cr0.ne) (raise .x87Error)
  whenShownIf .mmxResetsTopFirst moved do
  x87Wait
  { r with x87.status.top := 0#3 }
  | .mem a => loadForMmx (readMem .b64 a)
  | .mmx dst src => do
  | .reg m => readMmx m
  | .vec v => (operands v).run source f
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! MMX operands. An MMX instruction marks every x87 register in use and resets the stack top.
/-- A load that succeeds may be made again, and then fault with the stack top reset. -/
/-- SSSE3 acts as if CR0.NE were set (SDM 1 12.8.2). Here any MMX instruction may. -/
@[expose] public section
def beginMmx : Sem Unit := do
def enterMmx (r : Regs) : Regs :=
def loadForMmx {α : Type} (m : Sem α) : Sem α := do
def MmxMem.read : MmxMem → Sem (Bits 64)
def OrMmx.run {α : Type} (operands : α → Operands) (source : Shape → Shape) (f : VecFn) :
def readMmx (m : MReg) : Sem (Bits 64) := do return Bits.zext 64 ((← regs).x87.reg.get m.number)
def resetTop (r : Regs) : Regs :=
def writeMmx (m : MReg) (x : Bits 64) : Sem Unit :=
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.Simd.VecOperand
public import X86.Insn.X87.Wait
SDM 3A 15.2, APM 1 5.12. -/
