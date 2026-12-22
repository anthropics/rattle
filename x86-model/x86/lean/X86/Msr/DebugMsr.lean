














    let kept ← (maskRule (← cpu).asReported i).accept (Bits.zext 64 (d.mask.get i)) v
    let kept ← (← debugCtlRuleFor (old ^^^ v)).accept old v
    let old := d.debugCtl.toBits
    modifyRegs fun r => { r with debug := { d with debugCtl := .ofBits kept } }
    modifyRegs fun r => { r with debug := { d with mask := d.mask.set i (Bits.zext 32 kept) } }
    pure { rule with writable := rule.writable.setBit 14 (← PlatformMsr.freezesInSmm) }
   (0xC001101B#32, mask 3#2), (0xC0011027#32, mask 0#2)].lookup index
  .control (bitsBelow (if c.has .wideBreakpointMasks || i == 0#2 then 32 else 12)) everyBit
  .serializing (reg.implemented ·) (fun r => reg.read r.debug) reg.write
  [(debugCtlIndex, debugCtl), (0xC0011019#32, mask 1#2), (0xC001101A#32, mask 2#2),
  else { MsrRule.control writable intelDefined with unmodelled := bitsAt [7] }
  if !changed.bit 14 then pure rule else do
  if c.hasQuirk .amdRegisters then .control writable everyBit
  let d := (← regs).debug
  let intelDefined := bitsBelow 16 &&& ~~~bitsAt [3, 4, 5]
  let rule := debugCtlRule (← cpu).asReported
  let writable := bitsAt [0, 1] ||| c.bitsFor [(2, .busLockDetect), (15, .rtm)]
  match reg with
  | debugCtl
  | debugCtl => disturb (Bits.ofBool 64 d.debugCtl.lbr) d.debugCtl.toBits
  | debugCtl => do
  | debugCtl => true
  | mask (i : Bits 2)
  | mask _ => c.has .breakpointMasks
  | mask i => do
  | mask i => pure (Bits.zext 64 (d.mask.get i))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The MSRs that extend the debug registers. SDM 3B 20.4.1 and 21.4.2, APM 2 13.1.1.6 and
/-- Bit 14 can change if a capability register reports it. SDM 3B 22.8. -/
/-- Branch recording may be absent, or stopped by a counter's interrupt. -/
/-- Storing branches in memory (bit 7) is not modelled. AMD's unused bits vary by family. -/
/-- The bits that some kind of breakpoint uses. -/
13.1.7. -/
@[expose] public section
def debugCtlIndex : Bits 32 := 0x1D9#32
def debugCtlRule (c : CpuModel) : MsrRule :=
def debugCtlRuleFor (changed : Bits 64) : Sem MsrRule := do
def implemented (c : CpuModel) : DebugMsr → Bool
def maskRule (c : CpuModel) (i : Bits 2) : MsrRule :=
def ofIndex (index : Bits 32) : Option DebugMsr :=
def read (d : Debug) : DebugMsr → Sem (Bits 64)
def spec (reg : DebugMsr) : MsrSpec :=
def write (reg : DebugMsr) (v : Bits 64) : Sem Unit := do
end DebugMsr
end X86.Insn
inductive DebugMsr
module
namespace DebugMsr
namespace X86.Insn
open Sem
public import X86.Msr.MsrSpec
public import X86.Msr.PlatformMsr
