













  .serializing (·.has reg.feature) (fun r => pure (reg.read r)) reg.write
  [(0x1C#32, userMsrCtl), (0xD93#32, pasid)].lookup index
  modifyRegs fun r => reg.assign r v
  reg.admit (← cpu) v
  | pasid => .enqcmd
  | pasid => gpIf (!Bits.subsetOf v pasidBits)
  | pasid => r.pasid
  | pasid => { r with pasid := v }
  | userMsrCtl => .userMsr
  | userMsrCtl => gpIf (!c.canonical v || v.slice 1 11 != 0#11)
  | userMsrCtl => r.userMsrCtl
  | userMsrCtl => { r with userMsrCtl := v }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The MSRs that set up URDMSR, UWRMSR and ENQCMD. SDM 4 Table 2-2. -/
/-- The identifier and its valid bit. -/
@[expose] public section
def admit (c : CpuModel) (v : Bits 64) : MiscMsr → Sem Unit
def assign (r : Regs) (v : Bits 64) : MiscMsr → Regs
def feature : MiscMsr → Feature
def ofIndex (index : Bits 32) : Option MiscMsr :=
def pasidBits : Bits 64 := bitsBelow 20 ||| bitsAt [31]
def read (r : Regs) : MiscMsr → Bits 64
def spec (reg : MiscMsr) : MsrSpec :=
def write (reg : MiscMsr) (v : Bits 64) : Sem Unit := do
end MiscMsr
end X86.Insn
inductive MiscMsr | userMsrCtl | pasid
module
namespace MiscMsr
namespace X86.Insn
open Sem
public import X86.Msr.Masks
public import X86.Msr.MsrSpec
