-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Virtual8086
public import X86.Insn.System.FlagInstr

/-! Instructions that enter and leave the kernel. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- A fault on the way to the handler is a fault of the instruction itself. -/
def softwareInterrupt (e : Interrupt) : Sem Unit := do
  unlessShown .deliveryKeepsBuffer (fence .drain)
  reportDebug e
  dropHeldCauses
  Delivery.enter e

def execInt (e : Interrupt) : Sem Unit := do
  let r ← regs
  readingAhead (if r.inV86Mode && r.cr4.vme then [void (Vme.entry e.vector)] else []) do
    if ← Vme.takes e.vector then do
      dropHeldCauses
      Vme.deliver e.vector
    else do
      gpIf r.ioplSensitive
      softwareInterrupt e

def checkFastTarget (rip : Bits 64) : Sem Unit := do
  when (← quirk .syscallChecksTarget) (checkTarget rip)

def syscallLongMode : Sem Unit := do
  let r ← regs
  let entry := if r.in64BitMode then r.lstar else r.cstar
  let bad := !Segmentation.canonical r entry
  checkFastTarget entry
  gpIf (bad && !(← showsIf .syscallUnchecked bad))
  when (stackBits r == 32) (unlessShown .upperRspFree clearUpperRsp)
  setCode (.flatCode64 r.star.kernel ring0) ring0
  enterShadowFast r
  setGpr .rcx r.rip
  setGpr .r11 r.rflags
  setSegment .ss (.flatData (r.star.kernel.plus 1#13) ring0)
  setRflags (r.rflags &&& ~~~r.fmask)
  modifyRegs fun s => { s with rip := entry }
  setTracker .waiting

/-- Outside long mode APM 3 SYSCALL leaves the shadow stack alone; APM 2 18.7 does not. -/
def syscall32 : Sem Unit := do
  let r ← regs
  setCode (.flatCode32 r.star.kernel ring0) ring0
  setGpr .rcx r.rip
  setSegment .ss (.flatData (r.star.kernel.plus 1#13) ring0)
  setSystemFlags fun f => { f with vm := false, ie := false }
  when r.cr4.cet (maybe (enterShadowFast r))
  jump (Bits.zext 64 r.star.legacyEntry)

/-- SDM 2 SYSCALL contradicts itself on whether FRED needs EFER.SCE. -/
def execSyscall : Sem Unit := do
  let r ← regs
  when (!r.efer.sce) (if r.cr4.fred then maybe ud else ud)
  dropHeldHits
  if r.cr4.fred then Fred.enter .syscall
  else if r.efer.lma then syscallLongMode
  else syscall32

def sysenterWithoutFred : Sem Unit := do
  let r ← regs
  let cs := { r.sysenter.cs with rpl := ring0 }
  udIf (r.efer.lma && (← quirk .sysenterLegacyOnly))
  gpIf (cs.isNull || r.inRealMode)
  dropHeldHits
  setSystemFlags fun f => { f with vm := false, ie := false }
  setCode (if r.efer.lma then .flatCode64 cs ring0 else .flatCode32 cs ring0) ring0
  enterShadowFast r
  let width := (← regs).addressWidth
  jump (width.wrap r.sysenter.rip)
  whenShownIf .sysenterCopiesTracker r.inV86Mode (modifyRegs (·.withTracker r.cet.user.tracker))
  setTracker .waiting
  setSegment .ss (.flatData (cs.plus 1#13) ring0)
  setGpr .rsp (width.wrap r.sysenter.rsp)

def execSysenter : Sem Unit := do
  if (← regs).cr4.fred then Fred.enter .sysenter else sysenterWithoutFred

def returnTarget (size : Size32Up) : Sem (Bits 64) := do
  let rip := size.wrap (← gpr .rcx)
  checkFastTarget rip
  pure rip

/-- User code of either width; the 64-bit selector is two entries after `first`. -/
def setUserCode (first : Selector) (size : Size32Up) : Sem Unit := do
  dropHeldHits
  setCode (if size == .b64 then .flatCode64 (first.plus 2#13) ring3 else .flatCode32 first ring3)
    ring3
  let r ← regs
  when r.shadowActive (setSsp (r.cet.plSsp.get ring3))
  narrowSsp

def execSysret (size : Size32Up) : Sem Unit := do
  let r ← regs
  let stack := r.star.user.plus 1#13
  gpIf r.inRealMode
