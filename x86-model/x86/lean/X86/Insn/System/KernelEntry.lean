























        let (outer, cs) ← inTurnLocking .frameFaultsReorder stack code
        pure (cs, outer)
      (do return some (← farOnStack .frameFaultsReorder size (3 * size.bytes)))
      (farUnder .loadsReorder .frameFaultsReorder size 0)
      dropHeldCauses
      else inTurnLocking .frameFaultsReorder code stack
      gpIf r.ioplSensitive
      softwareInterrupt e
      Vme.deliver e.vector
     else .flatData { stack with rpl := ring3 } ring3)
    (if ← quirk .sysretKeepsStackSegment then { r.ss with selector := stack }
    (whenQuirkIf .refusedIretReads r.cr4.vme (void frame))
    else do
    if (← regs).nmiBlocked && !(← quirk .faultingIretUnblocksNmi) then anyBool else pure true
    if ← shows .frameFaultsReorder then free else faultsInOrder free ordered
    if ← Vme.takes e.vector then do
    iretToV86 (.ofBits flags)
    let (popped, target) ← inTurn .frameFaultsReorder (stackWord size (2 * size.bytes))
    let code := returnSegment target.selector
    let rest ← if ← quirk .iretReadsStackFirst then do
    let stack := interruptedStack size target.selector
    parLocking (do returnSegment (← stackSelector size size.bytes))
    pure ((popped, target.offset), rest)
    pure (some (← farOnStack .frameFaultsReorder size (3 * size.bytes)))
    pure 0#64
    raiseIf e.isNestedPageFault e
    ring3
    setRflags flags
  -- A 64-bit frame is read in any order already.
  beforeFault (checkFlagAccess size)
  checkFastTarget entry
  checkFastTarget rip
  Delivery.enter e
  dropHeldCauses
  dropHeldHits
  dropHeldHits
  dropHeldHits
  else callerStack .iret size (3 * size.bytes) cs
  else early (iretProtected size)
  else farReturnFrame .iret size (3 * size.bytes)
  else if r.cpl == ring0 && !r.efer.lma then early (iretFromCpl0 size)
  else if r.efer.lma then syscallLongMode
  else if r.systemFlags.nt then iretTask
  else modifyRegs fun r => { r with nmiBlocked := false }
  else returnRealTo (3 * size.bytes) target
  else setSystemFlags fun f => { f with ie := true }
  else syscall32
  enterShadowFast r
  enterShadowFast r
  gpIf (bad && !(← showsIf .syscallUnchecked bad))
  gpIf (cs.isNull || r.inRealMode)
  gpIf (r.sysenter.cs.isNull || r.inRealMode)
  gpIf (size == .b64 && !canonical)
  gpIf (← regs).efer.lma
  gpIf (← showsIf .narrowTargetCanonical (!canonical && r.efer.lma))
  gpIf r.inRealMode
  if !(SystemFlags.ofBits flags).vm then iretProtected size else do
  if (← regs).cr4.fred then Fred.enter .sysenter else sysenterWithoutFred
  if (← regs).in64BitMode then
  if (← regs).in64BitMode then do
  if evenIfFaulting then persist fun r => { r with nmiBlocked := false }
  if r.cr4.fred then Fred.enter .syscall
  if r.in64BitMode then setRflags (r.gpr.get .r11)
  if r.in8086Mode then iret8086 size
  if ← shows .frameFaultsReorder then returnReal size (3 * size.bytes)
  jump (Bits.zext 64 r.star.legacyEntry)
  jump (size.wrap (r.gpr.get .rdx))
  jump (width.wrap r.sysenter.rip)
  let ((rflags, rip), cs, outer) ←
  let (popped, target) ← frame
  let bad := !Segmentation.canonical r entry
  let canonical := [Gpr.rcx, .rdx].all fun g => Segmentation.canonical r (r.gpr.get g)
  let cs := { r.sysenter.cs with rpl := ring0 }
  let early := readingFrames size (if r.in64BitMode then [] else [1, 3, 4].map (· * size.bytes))
  let entry := if r.in64BitMode then r.lstar else r.cstar
  let evenIfFaulting ←
  let flags := stackWord size (2 * size.bytes)
  let flags ← onFault (stackWord size (2 * size.bytes)) fun e => do
  let flagsAndRip := par (stackWord size (2 * size.bytes)) (stackWord size 0)
  let frame := inTurn .frameFaultsReorder flags (farOnStack .frameFaultsReorder size 0)
  let free := parLocking flagsAndRip (iretFrame size)
  let ordered := do
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let rip := size.wrap (← gpr .rcx)
  let rip ← returnTarget size
  let stack := r.star.user.plus 1#13
  let width := (← regs).addressWidth
  match outer with
  modifyRegs fun s => { s with rip := entry }
  modifyRegs fun s => { s with rip := rip }
  narrowSsp
  popFlags .vifIretKeepsTf size popped
  pure rip
  readingAhead (if r.inV86Mode && r.cr4.vme then [void (Vme.entry e.vector)] else []) do
  reportDebug e
  restoreFlags size rflags
  serialize
  setCode (.flatCode32 r.star.kernel ring0) ring0
  setCode (.flatCode64 r.star.kernel ring0) ring0
  setCode (if r.efer.lma then .flatCode64 cs ring0 else .flatCode32 cs ring0) ring0
  setCode (if size == .b64 then .flatCode64 (first.plus 2#13) ring3 else .flatCode32 first ring3)
  setGpr .r11 r.rflags
  setGpr .rcx r.rip
  setGpr .rcx r.rip
  setGpr .rsp (size.wrap (r.gpr.get .rcx))
  setGpr .rsp (width.wrap r.sysenter.rsp)
  setRflags (r.rflags &&& ~~~r.fmask)
  setSegment .ss
  setSegment .ss (.flatData ((← regs).cs.selector.plus 1#13) ring3)
  setSegment .ss (.flatData (cs.plus 1#13) ring0)
  setSegment .ss (.flatData (r.star.kernel.plus 1#13) ring0)
  setSegment .ss (.flatData (r.star.kernel.plus 1#13) ring0)
  setSystemFlags fun f => { f with nt := false }
  setSystemFlags fun f => { f with rf := false, vm := false }
  setSystemFlags fun f => { f with vm := false, ie := false }
  setSystemFlags fun f => { f with vm := false, ie := false }
  setTracker .waiting
  setTracker .waiting
  setUserCode (r.sysenter.cs.plus 2#13) size
  setUserCode r.star.user size
  stuckIf (r.inV86Mode && r.cr4.vme && Bits.ult r.cs.limit 0xFFFF#32)
  TaskSwitch.resume.run (← (← Tss.current).readSelector 0)
  udIf (r.efer.lma && (← quirk .sysenterLegacyOnly))
  unblockNmi
  unlessShown .deliveryKeepsBuffer (fence .drain)
  when (!r.efer.sce) (if r.cr4.fred then maybe ud else ud)
  when (stackBits r == 32) (unlessShown .upperRspFree clearUpperRsp)
  when (← quirk .syscallChecksTarget) (checkTarget rip)
  when r.cr4.cet (maybe (enterShadowFast r))
  when r.shadowActive (setSsp (r.cet.plSsp.get ring3))
  whenShown .frameFaultsReorder (scratch do popFlags .vifIretKeepsTf size (← flags))
  whenShown .frameFaultsReorder (void (par flags (scratch (returnReal size 0))))
  whenShownIf .sysenterCopiesTracker r.inV86Mode (modifyRegs (·.withTracker r.cet.user.tracker))
  whenShownIf .v86IretClearsRf r.inV86Mode clearResumeFlag
  | none => returnOnStack .iret cs rip (3 * size.bytes)
  | some stack => returnWithStack .iret cs rip stack
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Instructions that enter and leave the kernel. -/
/-- A fault on the way to the handler is a fault of the instruction itself. -/
/-- A return to 32-bit code may check the whole of both registers. -/
/-- An IRET that then faults may leave NMIs blocked, except with `faultingIretUnblocksNmi`. -/
/-- Outside long mode APM 3 SYSCALL leaves the shadow stack alone; APM 2 18.7 does not. -/
/-- SDM 2 SYSCALL contradicts itself on whether FRED needs EFER.SCE. -/
/-- The code segment and stack to return to. 64-bit code always restores a stack. -/
/-- The frame may fault first. In virtual-8086 mode APM 3 IRET clears RF and the SDM loads it. In
/-- The popped flags may select virtual-8086 mode. After a fault it is a protected-mode frame. -/
/-- User code of either width; the 64-bit selector is two entries after `first`. -/
@[expose] public section
def checkFastTarget (rip : Bits 64) : Sem Unit := do
def execInt (e : Interrupt) : Sem Unit := do
def execIret (size : Size) : Sem Unit := do
def execSyscall : Sem Unit := do
def execSysenter : Sem Unit := do
def execSysexit (size : Size32Up) : Sem Unit := do
def execSysret (size : Size32Up) : Sem Unit := do
def interruptedStack (size : Size) (cs : Selector) : Sem (Option FarAddress) := do
def iret8086 (size : Size) : Sem Unit := do
def iretFrame (size : Size) : Sem (Segment × Option FarAddress) := do
def iretFromCpl0 (size : Size) : Sem Unit := do
def iretProtected (size : Size) : Sem Unit := do
def iretTask : Sem Unit := do
def returnTarget (size : Size32Up) : Sem (Bits 64) := do
def setUserCode (first : Selector) (size : Size32Up) : Sem Unit := do
def softwareInterrupt (e : Interrupt) : Sem Unit := do
def syscall32 : Sem Unit := do
def syscallLongMode : Sem Unit := do
def sysenterWithoutFred : Sem Unit := do
def unblockNmi : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.System.FlagInstr
public import X86.Insn.System.Virtual8086
that mode a CS limit below FFFFH, which only VMRUN loads, is not modelled under CR4.VME. -/
