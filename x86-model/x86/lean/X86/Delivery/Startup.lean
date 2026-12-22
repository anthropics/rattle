











        pe := false, mp := false, em := false, ts := false, ne := false, wp := false, am := false
        pg := false, spare := 0#64 }
      (modifyRegs fun r => { r with debug.mask := Debug.initial.mask })
      (modifyRegs fun r => { r with xcr0 := (Xcr0.ofBits 1#64).getD r.xcr0 })
      { r with tr.accessRights := rights, tr.size := .b16 })
      { r.cr0 with
    cr0 :=
    cr2 := 0#64, cr3 := .ofBits 0#64, cr4 := .ofBits 0#64, cr8 := 0#4, efer := .initial
    cs := .initial (.ofBits 0xF000#16) 0xFFFF0000#64
    debug := { Debug.initial with mask := r.debug.mask, debugCtl := r.debug.debugCtl }
    gdtr := low, idtr := low, ldtr := ⟨.null ring0, low.table, 0x82#16⟩
    gpr := cleared.set .rdx (Bits.zext 64 c.modelLeaf.eax)
    hidden := { HiddenRegs.initial with xrstorInfo := r.xrstorInfo } }
    let rights ← anyOf 0x83#16 [0x82#16]
    maybe (modifyRegs fun r =>
    maybe (modifyRegs fun r => { r with cs.kind := readableCode })
    maybe (modifyRegs fun r => { r with xss := 0#64 })
    rip := 0xFFF0#64, flags := .ofBits 0#64, systemFlags := .ofBits 0#64, cpl := ring0
    ss := data, ds := data, es := data, fs := data, gs := data
    tr := ⟨⟨.null ring0, low.table, 0x8B#16⟩, .b32⟩
    unlessShownBare .initKeepsControls
    unlessShownBare .initKeepsControls
    virt := r.virt.afterInit
   fun r => { r with cet := Cet.initial.save ring0 (r.cet.plSsp.get ring0) }]
  [fun r => { r with ssp := 0#64 }, fun r => { r with cet := r.cet.save ring0 0#64 },
  begin
  fence .discardPrefetch
  if (← ask .readApic).bsp then begin else stop .waitForSipi
  if ← quirk .amdApic then maybe settle else settle
  let c ← cpu
  let cleared := (List.range 16).foldl (fun t n => t.set (.ofNumber n) 0#64) r.gpr
  let cs := Segment.initial (.ofBits (page ++ 0#8)) (Bits.zext 64 (page ++ 0#12))
  let data := Segment.initial (.null ring0) 0#64
  let low : TableRegister := ⟨0#64, 0xFFFF#16⟩
  let settle := writeApic fun a => { a with priorityRaced := false }
  maybe (setUintr fun u => { u with uinv := 0#8 })
  maybe (setUintr fun u => { u with uirr := 0#64 })
  maybe (writeApic fun a => { a with lvt := .ofFn (unmaskExtended a) })
  maybe (writeApic fun a => { a with nmiPending := false })
  maybe (writeApic fun a => { a with nmiSources := 0#16 })
  modifyRegs fun r => { r with cs := cs, rip := 0#64 }
  persist (·.afterInit c)
  Sem.forM (fun clear => maybe (modifyRegs clear)) clearCet
  usuallyKeepUpperHalves .initUpperHalvesFree
  when (!(← quirk .amdInit)) (maybe (modifyRegs fun r => { r with kernelGsBase := 0#64 }))
  when (← regs).uintr.uif (maybe (setUintr fun u => { u with uif := false }))
  whenQuirk .amdInit do
  { r with
  | .extended _ => { LvtEntry.initial with masked := false }
  | s => a.lvt.get s
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! INIT puts a processor in real mode, the 16-bit mode without protection or paging. Vector
/-- A non-maskable interrupt that arrived earlier, or its source, may be lost. User interrupts
/-- APM 2 Table 16-2 leaves AMD's further sources unmasked; 16.3.1 masks every source. -/
/-- SDM 3A Table 12-1 omits them, so INIT may clear each of SSP, the saved one for level 0, which
/-- The registers after INIT: real mode at the reset address, with EDX identifying the processor.
12.1, APM 2 Table 14-1 against 5.5.3). SDM 3A 11.4, APM 2 14.1. -/
14-2) or marked as a local table, and XCR0, XSS and breakpoint masks reset (against 14-1, 14-2);
@[expose] public section
a dropped request may leave a spurious interrupt. -/
def begin : Sem Unit := do
def clearCet : List (Regs → Regs) :=
def init : Sem Unit := do
def readableCode : SegmentKind := .codeSegment .code16 true false
def Regs.afterInit (r : Regs) (c : CpuModel) : Regs :=
def sipi (page : Bits 8) : Sem Unit := do
def unmaskExtended (a : Apic) : LvtSource → LvtEntry
end Startup
end X86
FRED shares, and the other CET registers. -/
may be masked and lose their requests and vector, and CET registers may be cleared, on Intel also
module
namespace Startup
namespace X86
open Sem
public import X86.Sem.Access
public import X86.Sem.Registers
registers and most MSRs are kept. Cached translations may be kept too (SDM 3A Table 12-1 against
Registers not set here are kept. -/
the base for SWAPGS (against SDM 3A 12.1). On AMD, CS may be code, the task 16-bit (APM 2 Table
