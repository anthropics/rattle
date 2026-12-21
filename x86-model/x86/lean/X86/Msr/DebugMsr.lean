-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Msr.PlatformMsr

/-! The MSRs that extend the debug registers. SDM 3B 20.4.1 and 21.4.2, APM 2 13.1.1.6 and
13.1.7. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive DebugMsr
  | debugCtl
  | mask (i : Bits 2)

namespace DebugMsr

def debugCtlIndex : Bits 32 := 0x1D9#32

def ofIndex (index : Bits 32) : Option DebugMsr :=
  [(debugCtlIndex, debugCtl), (0xC0011019#32, mask 1#2), (0xC001101A#32, mask 2#2),
   (0xC001101B#32, mask 3#2), (0xC0011027#32, mask 0#2)].lookup index

def implemented (c : CpuModel) : DebugMsr → Bool
  | debugCtl => true
  | mask _ => c.has .breakpointMasks

/-- Branch recording may be absent, or stopped by a counter's interrupt. -/
def read (d : Debug) : DebugMsr → Sem (Bits 64)
  | debugCtl => disturb (Bits.ofBool 64 d.debugCtl.lbr) d.debugCtl.toBits
  | mask i => pure (Bits.zext 64 (d.mask.get i))
