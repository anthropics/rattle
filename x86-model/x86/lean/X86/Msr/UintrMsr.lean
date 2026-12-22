











    gpIf (!c.canonical v)
    mayGpIf (v.slice 1 2 != 0#2)
   (0x989#32, .upid), (0x98A#32, .uitt)].lookup index
  .serializing (·.has .uintr) (fun r => pure (reg.read r.uintr)) reg.write
  [(0x985#32, uirr), (0x986#32, .handler), (0x987#32, .stackAdjust), (0x988#32, .misc),
  reg.admit (← cpu) v
  setUintr fun u => reg.assign u v
  | .handler => gpIf (!c.canonical v)
  | .handler => u.handler
  | .handler => { u with handler := v }
  | .misc => Bits.zext 64 (u.uinv ++ u.uittSize)
  | .misc => gpIf (v >>> 40 != 0#64)
  | .misc => { u with uinv := v.slice 32 8, uittSize := v.slice 0 32 }
  | .stackAdjust => do
  | .stackAdjust => u.stackAdjust
  | .stackAdjust => { u with stackAdjust := v }
  | .uirr => pure ()
  | .uirr => u.uirr
  | .uirr => { u with uirr := v }
  | .uitt => gpIf (!c.canonical v || v.slice 1 3 != 0#3)
  | .uitt => u.uittAddr
  | .uitt => { u with uittAddr := v }
  | .upid => gpIf (!c.canonical v || v.slice 0 6 != 0#6)
  | .upid => u.upidAddr
  | .upid => { u with upidAddr := v }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The MSRs that set up user interrupts. SDM 3A 9.3.2. -/
/-- Only SDM 4 Table 2-2 reserves two bits of the stack adjustment. -/
@[expose] public section
def admit (c : CpuModel) (v : Bits 64) : UintrMsr → Sem Unit
def assign (u : Uintr) (v : Bits 64) : UintrMsr → Uintr
def ofIndex (index : Bits 32) : Option UintrMsr :=
def read (u : Uintr) : UintrMsr → Bits 64
def spec (reg : UintrMsr) : MsrSpec :=
def write (reg : UintrMsr) (v : Bits 64) : Sem Unit := do
end UintrMsr
end X86.Insn
inductive UintrMsr | uirr | handler | stackAdjust | misc | upid | uitt
module
namespace UintrMsr
namespace X86.Insn
open Sem
public import X86.Msr.MsrSpec
public import X86.Sem.Registers
