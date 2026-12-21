














  (!c.has .cetSs && v.slice 0 2 != 0#2) || (!c.has .cetIbt && v >>> 2 != 0#64)
  .serializing (reg.implemented ·) (fun r => pure (reg.read r.cet)) reg.write
  else [(0x6A0#32, uCet), (0x6A2#32, sCet), (0x6A8#32, isstAddr)].lookup index
  gpIf ((CetControl.ofBits v).toBits != v || !c.canonical v)
  gpIf (lacksBits c v)
  if index &&& ~~~3#32 == 0x6A4#32 then some (plSsp (index.slice 0 2))
  mayGpIf (lacksBits c.asReported v)
  modifyRegs fun r => { r with cet := reg.assign r.cet v }
  reg.admit (← cpu) v
  | isstAddr => c.has .cetSs
  | isstAddr => gpIf (!c.canonical v)
  | isstAddr => x.isstAddr
  | isstAddr => { x with isstAddr := v }
  | plSsp (level : Bits 2)
  | plSsp _ => gpIf (v.slice 0 2 != 0#2 || !c.canonical v)
  | plSsp level => c.has .cetSs || (c.has .fred && level == ring0)
  | plSsp level => x.plSsp.get level
  | plSsp level => x.save level v
  | sCet => x.kernel.toBits
  | sCet => { x with kernel := .ofBits v }
  | uCet => x.user.toBits
  | uCet => { x with user := .ofBits v }
  | uCet | sCet => admitControl c v
  | uCet | sCet => c.has .cetSs || c.has .cetIbt
  | uCet | sCet | isstAddr
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The MSRs of control-flow enforcement. SDM 4 Table 2-2, APM 2 18.12. -/
/-- Reserved bits, and a tracker both waiting and suppressed, do not survive `ofBits`. -/
@[expose] public section
def admit (c : CpuModel) (v : Bits 64) : CetMsr → Sem Unit
def admitControl (c : CpuModel) (v : Bits 64) : Sem Unit := do
def assign (x : Cet) (v : Bits 64) : CetMsr → Cet
def implemented (c : CpuModel) : CetMsr → Bool
def lacksBits (c : CpuModel) (v : Bits 64) : Bool :=
def ofIndex (index : Bits 32) : Option CetMsr :=
def read (x : Cet) : CetMsr → Bits 64
def spec (reg : CetMsr) : MsrSpec :=
def write (reg : CetMsr) (v : Bits 64) : Sem Unit := do
end CetMsr
end X86.Insn
inductive CetMsr
module
namespace CetMsr
namespace X86.Insn
open Sem
public import X86.Msr.MsrSpec
