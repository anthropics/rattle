-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.ControlReg
public import X86.Insn.System.DebugReg
public import X86.Insn.System.FredReturn
public import X86.Insn.System.Invalidate
public import X86.Insn.System.KernelEntry
public import X86.Insn.System.MsrList
public import X86.Syntax.System

/-! The instructions a kernel uses to set up protection, paging and interrupts. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- A 16-bit operand size leaves 24 bits of the base. -/
def readTableRegister (size : Size16Up) (a : Address) : Sem TableRegister := do
  let width := if size == .b64 then Size.b64 else .b32
  let (limit, address) ←
    loadInTurn .systemChecksReorder (readMem .b16 a) (readMem width (a.plus 2))
  let base := Bits.zext 64 (address.slice 0 (max 24 size.bits))
  gpIf (!(← cpu).canonical base)
  pure ⟨base, limit⟩

/-- A local table or task segment, described in the global table, by two entries in 64-bit mode.
APM 2 4.8.3. -/
def readSystemSegment (s : Selector) (type : Bits 5) : Sem (SystemSegment × Size16To32) := do
  let code : ErrorCode := ⟨.segment s, false⟩
  let lowerHalf := fun (wide : Bool) => do
    whenQuirkIf .ltrReadsBothFirst (wide && type != Descriptor.localTable) do
      maybe (void (readDescriptor s 0 false))
      void (readDescriptor s 1 false)
    let lower ← readDescriptor s 0 false
    raiseIf (!lower.hasType (← regs) type) (.generalProtection code)
    raiseIf (!lower.present) (.segmentNotPresent code)
    pure lower
  let upperHalf : Sem Descriptor := do
    let upper ← readDescriptor s 1 false
    raiseIf (upper.type != 0#5 || !(← cpu).canonical (upper.bits <<< 32)) (.generalProtection code)
    pure upper
  raiseIf s.isLocal (.generalProtection code)
  let r ← regs
  let wide ← if r.in64BitMode then pure true else showsIf .lldtLtrReadTwoEntries r.efer.lma
  let (lower, upper) ←
    inTurn .systemChecksReorder (lowerHalf wide) (if wide then upperHalf else pure ⟨0#64⟩)
  let table : SystemTable := ⟨(upper.bits <<< 32) ||| (lower.segment s).base, lower.limit⟩
  pure (⟨s, table, lower.bits.slice 40 16⟩, lower.systemSize)

def execLldt (s : Selector) : Sem Unit := do
  let x ← if s.isNull then pure (.empty s)
    else do pure (← readSystemSegment s Descriptor.localTable).1
  modifyRegs fun r => { r with ldtr := x }

/-- Marks the task busy. A first attempt may leave the mark as it is and read again. -/
def execLtr (s : Selector) : Sem Unit := do
  let read := readSystemSegment s Descriptor.availableTask
  whenShown .systemChecksReorder do
    void read
    void (markType s false 1 true 0#64 fun _ => true)
  let (segment, size) ← read
  markTaskBusy s
  modifyRegs fun r => { r with tr := ⟨segment, size⟩ }

/-- The SDM both exempts conforming code from the privilege check and does not. -/
def execLkgs (s : Selector) : Sem Unit := do
  let strict ← anyBool
  let valid := fun (d : Segment) =>
    d.readable && (Bits.ule s.rpl d.dpl || (d.conforming && !strict))
  let x ← if s.isNull then pure (Segment.null s.rpl)
    else loadSegment s false valid .segmentNotPresent
  modifyRegs fun r => { r with gs := { x with base := r.gs.base }, kernelGsBase := x.base }

/-- With EFER.INTWB an interrupt may stop the instruction. That differs from one taken before it
only in RF and in a delay after STI or a load of SS, so it restarts only to change those.
APM 3 WBINVD. -/
def execWbinvd : Sem Unit := do
  serialize
  let start ← startRegs
  let delayed := start.interruptShadow != .none
  when (start.efer.intwb && (delayed || !start.systemFlags.rf)) (maybe do
    let resume := !delayed || (← anyBool)
    modifyRegs fun r =>
      { r with rip := start.rip, systemFlags.rf := resume })

def readWord (a : Address) (offset : Nat) : Sem (Bits 64) := do
  load 64 (← locateRun a offset 8 .read)

/-- A register at the width of the mode. -/
def readNative (g : Gpr) : Sem (Bits 64) := do return (← regs).addressWidth.wrap (← gpr g)

/-- The value that MOV writes to a control register. -/
def movedToCr (src : Gpr) : ControlReg → Sem (Bits 64)
  | .cr3 => do
    let whole := (← regs).cr4.pcide && (← quirk .narrowCr3MoveKeeps)
    pure ((← readNative src) ||| (← gpr src) &&& Bits.ofFlags 64 [(63, whole)])
  | _ => readNative src

def writeNative (g : Gpr) (v : Bits 64) : Sem Unit := do setGpr g ((← regs).addressWidth.wrap v)

def implicitAddress (size : Size16Up) : Sem (Bits 64) := do
  pure (Bits.zext 64 (← readGpr size.size .rax))

/-- How instructions reach control registers and MSRs. A host may stand in between. -/
structure SystemAccess where
  readCr : ControlReg → Sem (Bits 64)
  writeCr : ControlReg → Bits 64 → Sem Unit
  /-- CLTS, or LMSW with its operand. -/
  changeCr0 : (Cr0 → Cr0) → (operand : Bits 16) → Sem Unit
  readMsr : Bits 32 → Sem (Bits 64)
  writeMsr : Bits 32 → Bits 64 → Sem Unit

def SystemAccess.direct : SystemAccess where
  readCr cr := cr.shown
  writeCr cr v := cr.write v
  changeCr0 f _ := modifyRegs fun r => { r with cr0 := f r.cr0 }
