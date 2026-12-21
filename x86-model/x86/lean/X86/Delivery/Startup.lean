-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Access
public import X86.Sem.Registers

/-! INIT puts a processor in real mode, the 16-bit mode without protection or paging. Vector
registers and most MSRs are kept. Cached translations may be kept too (SDM 3A Table 12-1 against
12.1, APM 2 Table 14-1 against 5.5.3). SDM 3A 11.4, APM 2 14.1. -/

@[expose] public section
namespace X86
open Sem

/-- The registers after INIT: real mode at the reset address, with EDX identifying the processor.
Registers not set here are kept. -/
def Regs.afterInit (r : Regs) (c : CpuModel) : Regs :=
  let cleared := (List.range 16).foldl (fun t n => t.set (.ofNumber n) 0#64) r.gpr
  let data := Segment.initial (.null ring0) 0#64
  let low : TableRegister := ⟨0#64, 0xFFFF#16⟩
  { r with
    gpr := cleared.set .rdx (Bits.zext 64 c.modelLeaf.eax)
    rip := 0xFFF0#64, flags := .ofBits 0#64, systemFlags := .ofBits 0#64, cpl := ring0
    cs := .initial (.ofBits 0xF000#16) 0xFFFF0000#64
    ss := data, ds := data, es := data, fs := data, gs := data
    gdtr := low, idtr := low, ldtr := ⟨.null ring0, low.table, 0x82#16⟩
    tr := ⟨⟨.null ring0, low.table, 0x8B#16⟩, .b32⟩
    cr0 :=
      { r.cr0 with
        pe := false, mp := false, em := false, ts := false, ne := false, wp := false, am := false
        pg := false, spare := 0#64 }
    cr2 := 0#64, cr3 := .ofBits 0#64, cr4 := .ofBits 0#64, cr8 := 0#4, efer := .initial
    debug := { Debug.initial with mask := r.debug.mask, debugCtl := r.debug.debugCtl }
    virt := r.virt.afterInit
    hidden := { HiddenRegs.initial with xrstorInfo := r.xrstorInfo } }

namespace Startup

/-- APM 2 Table 16-2 leaves AMD's further sources unmasked; 16.3.1 masks every source. -/
def unmaskExtended (a : Apic) : LvtSource → LvtEntry
  | .extended _ => { LvtEntry.initial with masked := false }
  | s => a.lvt.get s

/-- SDM 3A Table 12-1 omits them, so INIT may clear each of SSP, the saved one for level 0, which
FRED shares, and the other CET registers. -/
def clearCet : List (Regs → Regs) :=
