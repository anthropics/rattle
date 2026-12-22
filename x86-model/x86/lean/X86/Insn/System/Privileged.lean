






















      (fun x => { x with pe := x.pe || v.bit 0, mp := v.bit 1, em := v.bit 2, ts := v.bit 3 }) v
      (inTurn .systemChecksReorder (readWord a 0) (readWord a 8))
      maybe (void (readDescriptor s 0 false))
      restart
      setResumeFlag
      void (readDescriptor s 1 false)
      { r with rip := start.rip, systemFlags.rf := resume })
    (Msr.ofIndex index).spec.afterWrite
    (← DebugReg.named dr).write (← readNative src)
    -- It runs again while a shootdown that this processor asked for is pending.
    -- LMSW can set PE but not clear it.
    checkHiddenSvm
    ControlReg.clobberFlags dst
    ControlReg.clobberFlags dst
    ControlReg.clobberFlags src
    ControlReg.clobberFlags src
    d.readable && (Bits.ule s.rpl d.dpl || (d.conforming && !strict))
    else do pure (← readSystemSegment s Descriptor.localTable).1
    else loadSegment s false valid .segmentNotPresent
    execInvpcid k context la
    execLldt (.ofBits (← selector.read))
    execLtr (.ofBits (← selector.read))
    gpIf (!Bits.subsetOf (Bits.zext 64 (← readGpr .b32 .rax)) enabled)
    gpIf ((← regs).efer.enhancedTlbi && (← readNative .rax) >>> 1 != 0#64)
    inTurn .systemChecksReorder (lowerHalf wide) (if wide then upperHalf else pure ⟨0#64⟩)
    Invlpgb.run ⟨← implicitAddress size, ← readGpr .b32 .rcx, ← readGpr .b32 .rdx⟩ size.size
    let (_, context, la) ← inTurn .systemChecksReorder (gpIf (k >>> 2 != 0#64))
    let enabled := (← PlatformMsr.setting IntelMsr.hresetEnable).getD 0#64
    let index ← readGpr .b32 .rcx
    let k ← readNative kind
    let lower ← readDescriptor s 0 false
    let resume := !delayed || (← anyBool)
    let table ← readTableRegister size a
    let table ← readTableRegister size a
    let upper ← readDescriptor s 1 false
    let v ← src.read
    let whole := (← regs).cr4.pcide && (← quirk .narrowCr3MoveKeeps)
    loadInTurn .systemChecksReorder (readMem .b16 a) (readMem width (a.plus 2))
    mayRequireCpl0
    mayRequireCpl0
    modifyRegs fun r =>
    modifyRegs fun r => { r with gdtr := table }
    modifyRegs fun r => { r with idtr := table }
    pure ((← readNative src) ||| (← gpr src) &&& Bits.ofFlags 64 [(63, whole)])
    pure ((← regs).cr4.fred || ((← regs).efer.lma && (← quirk .sysenterLegacyOnly)))
    pure ((← regs).in8086Mode || !(← regs).efer.svme)
    pure lower
    pure upper
    raiseIf (!lower.hasType (← regs) type) (.generalProtection code)
    raiseIf (!lower.present) (.segmentNotPresent code)
    raiseIf (upper.type != 0#5 || !(← cpu).canonical (upper.bits <<< 32)) (.generalProtection code)
    serialize
    serialize
    serialize
    serialize
    serialize
    unlessShown .lmswKeepsBuffer serialize
    unlessTrapped (shows .steppedHaltStops) halt
    via.changeCr0
    via.writeCr cr (← movedToCr src cr)
    via.writeMsr index (← readEdxEax)
    void (markType s false 1 true 0#64 fun _ => true)
    void read
    when ((← regs).breakpointDue != .no) (maybe (modifyRegs (setDue .perhaps)))
    when (← askPlatform .tlbsync) do
    whenQuirkIf .ltrReadsBothFirst (wide && type != Descriptor.localTable) do
    writeNative dst ((← DebugReg.named dr).read (← regs).debug)
    writeNative dst (← via.readCr cr)
  -- INVD discards modified cache lines, and the model has no data caches.
  /-- CLTS, or LMSW with its operand. -/
  changeCr0 : (Cr0 → Cr0) → (operand : Bits 16) → Sem Unit
  changeCr0 f _ := modifyRegs fun r => { r with cr0 := f r.cr0 }
  gpIf (!(← cpu).canonical base)
  i.execWith via
  i.require
  let (limit, address) ←
  let (lower, upper) ←
  let (segment, size) ← read
  let base := Bits.zext 64 (address.slice 0 (max 24 size.bits))
  let code : ErrorCode := ⟨.segment s, false⟩
  let delayed := start.interruptShadow != .none
  let early := !invalid && (← quirk .gdBeforePrivilege)
  let invalid := DebugReg.isAlias dr && (← regs).cr4.de
  let lowerHalf := fun (wide : Bool) => do
  let r ← regs
  let read := readSystemSegment s Descriptor.availableTask
  let start ← startRegs
  let strict ← anyBool
  let table : SystemTable := ⟨(upper.bits <<< 32) ||| (lower.segment s).base, lower.limit⟩
  let upperHalf : Sem Descriptor := do
  let valid := fun (d : Segment) =>
  let wide ← if r.in64BitMode then pure true else showsIf .lldtLtrReadTwoEntries r.efer.lma
  let width := if size == .b64 then Size.b64 else .b32
  let x ← if s.isNull then pure (.empty s)
  let x ← if s.isNull then pure (Segment.null s.rpl)
  load 64 (← locateRun a offset 8 .read)
  markTaskBusy s
  modifyRegs fun r => { r with gs := { x with base := r.gs.base }, kernelGsBase := x.base }
  modifyRegs fun r => { r with ldtr := x }
  modifyRegs fun r => { r with tr := ⟨segment, size⟩ }
  pure (Bits.zext 64 (← readGpr size.size .rax))
  pure (⟨s, table, lower.bits.slice 40 16⟩, lower.systemSize)
  pure invalid
  pure ⟨base, limit⟩
  raiseIf s.isLocal (.generalProtection code)
  readCr : ControlReg → Sem (Bits 64)
  readCr cr := cr.shown
  readMsr : Bits 32 → Sem (Bits 64)
  readMsr index := (Msr.ofIndex index).read
  requireCpl0
  serialize
  udIf (← i.raisesUd)
  when (start.efer.intwb && (delayed || !start.systemFlags.rf)) (maybe do
  when (← usually .systemChecksReorder early) DebugReg.checkGuard
  whenShown .systemChecksReorder do
  writeCr : ControlReg → Bits 64 → Sem Unit
  writeCr cr v := cr.write v
  writeMsr : Bits 32 → Bits 64 → Sem Unit
  writeMsr index := (Msr.ofIndex index).write
  | .clac => setSystemFlags fun f => { f with ac := false }
  | .clac | .stac | .lkgs _ => do return (← regs).cpl != ring0
  | .clts => via.changeCr0 (fun x => { x with ts := false }) 0#16
  | .cr3 => do
  | .erets => execErets
  | .erets | .eretu => do return !(← regs).cr4.fred || (← regs).cpl != ring0
  | .eretu => execEretu
  | .hlt => do  -- a trap held by a load of SS need not prevent the halt
  | .hlt | .movToCr _ _ | .movFromCr _ _ | .lmsw _ | .clts | .lgdt _ _ | .lidt _ _
  | .hreset => do
  | .invd => stuck .memory
  | .invlpg _ | .invpcid _ _ | .invd | .wbinvd | .wbnoinvd | .repneWbinvd | .hreset => pure false
  | .invlpg a => execInvlpg a
  | .invlpga _ => do
  | .invlpga size => do execInvlpga (← readGpr .b32 .rcx) (← implicitAddress size)
  | .invlpgb size => do
  | .invpcid kind a => do
  | .lgdt size a => do
  | .lidt size a => do
  | .lkgs selector => do execLkgs (.ofBits (← selector.read))
  | .lldt _ | .ltr _ | .invlpgb _ | .tlbsync => do return (← regs).in8086Mode
  | .lldt selector => do
  | .lmsw src => do
  | .ltr selector => do
  | .movFromCr dst cr => do
  | .movFromDr dst dr => do
  | .movToCr cr src => do
  | .movToDr dr _ | .movFromDr _ dr => debugMoveRaisesUd dr
  | .movToDr dr src => do
  | .rdmsr => do writeEdxEax (← via.readMsr (← readGpr .b32 .rcx))
  | .rdmsr | .wrmsr | .wrmsrns | .rdmsrlist | .wrmsrlist | .rdmsrImm _ _ | .wrmsrnsImm _ _
  | .rdmsrImm dst index => do setGpr dst (← via.readMsr index)
  | .rdmsrlist => MsrList.run (MsrList.save via.readMsr)
  | .stac => setSystemFlags fun f => { f with ac := true }
  | .swapgs => do return (← regs).cr4.fred
  | .swapgs => swapGs
  | .sysexit _ => do
  | .sysexit size => execSysexit size
  | .sysret _ => do return !(← regs).efer.sce || (← regs).cr4.fred
  | .sysret size => execSysret size
  | .tlbsync => do
  | .wbinvd | .wbnoinvd | .repneWbinvd => execWbinvd
  | .wrmsr => do
  | .wrmsrlist => MsrList.run (MsrList.restore via.writeMsr)
  | .wrmsrns => do via.writeMsr (← readGpr .b32 .rcx) (← readEdxEax)
  | .wrmsrnsImm index src => do via.writeMsr index (← gpr src)
  | _ => readNative src
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The instructions a kernel uses to set up protection, paging and interrupts. -/
/-- A 16-bit operand size leaves 24 bits of the base. -/
/-- A local table or task segment, described in the global table, by two entries in 64-bit mode.
/-- A register at the width of the mode. -/
/-- How instructions reach control registers and MSRs. A host may stand in between. -/
/-- Marks the task busy. A first attempt may leave the mark as it is and read again. -/
/-- The faults for mode and privilege. -/
/-- The SDM both exempts conforming code from the privilege check and does not. -/
/-- The value that MOV writes to a control register. -/
/-- Whether the instruction is invalid in this state, which is mostly checked before privilege. -/
/-- With EFER.INTWB an interrupt may stop the instruction. That differs from one taken before it
@[expose] public section
APM 2 4.8.3. -/
APM 3 WBINVD. -/
def debugMoveRaisesUd (dr : Bits 3) : Sem Bool := do
def execLkgs (s : Selector) : Sem Unit := do
def execLldt (s : Selector) : Sem Unit := do
def execLtr (s : Selector) : Sem Unit := do
def execWbinvd : Sem Unit := do
def implicitAddress (size : Size16Up) : Sem (Bits 64) := do
def movedToCr (src : Gpr) : ControlReg → Sem (Bits 64)
def Privileged.execWith (via : SystemAccess) : Privileged → Sem Unit
def Privileged.raisesUd : Privileged → Sem Bool
def Privileged.require (i : Privileged) : Sem Unit := do
def Privileged.run (i : Privileged) : Sem Unit := i.runWith .direct
def Privileged.runWith (i : Privileged) (via : SystemAccess) : Sem Unit := do
def readNative (g : Gpr) : Sem (Bits 64) := do return (← regs).addressWidth.wrap (← gpr g)
def readSystemSegment (s : Selector) (type : Bits 5) : Sem (SystemSegment × Size16To32) := do
def readTableRegister (size : Size16Up) (a : Address) : Sem TableRegister := do
def readWord (a : Address) (offset : Nat) : Sem (Bits 64) := do
def SystemAccess.direct : SystemAccess where
def writeNative (g : Gpr) (v : Bits 64) : Sem Unit := do setGpr g ((← regs).addressWidth.wrap v)
end X86.Insn
module
namespace X86.Insn
only in RF and in a delay after STI or a load of SS, so it restarts only to change those.
open Sem
public import X86.Insn.System.ControlReg
public import X86.Insn.System.DebugReg
public import X86.Insn.System.FredReturn
public import X86.Insn.System.Invalidate
public import X86.Insn.System.KernelEntry
public import X86.Insn.System.MsrList
public import X86.Syntax.System
structure SystemAccess where
