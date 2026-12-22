











     (0x1D3#32, ssp3), (0x1D4#32, config)].lookup index
    [(0x1D0#32, stklvls), (0x1D1#32, ssp1), (0x1D2#32, ssp2),
  .serializing (·.has .fred) (fun r => pure (reg.read r.fred)) reg.write
  else
  gpIf (!reg.valid (← cpu) v)
  if index &&& ~~~3#32 == 0x1CC#32 then some (rsp (index.slice 0 2))
  modifyRegs (setFred fun f => reg.assign v f)
  stuckUnless (← quirk .fredDocumented)
  | config => c.canonical v && (FredConfig.ofBits v).toBits == v
  | config => f.config.toBits
  | config => { f with config := .ofBits v }
  | config | stklvls
  | rsp (level : StackLevel)
  | rsp _ => c.canonical v && v.slice 0 6 == 0#6
  | rsp level => f.rsp.get level
  | rsp level => { f with rsp := f.rsp.set level v }
  | ssp1 => f.ssp1
  | ssp1 => { f with ssp1 := v }
  | ssp1 | ssp2 | ssp3
  | ssp1 | ssp2 | ssp3 => c.canonical v && v.slice 0 3 == 0#3
  | ssp2 => f.ssp2
  | ssp2 => { f with ssp2 := v }
  | ssp3 => f.ssp3
  | ssp3 => { f with ssp3 := v }
  | stklvls => f.stklvls
  | stklvls => true
  | stklvls => { f with stklvls := v }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The MSRs that configure FRED. SDM 3A 8.2.3, APM 2 Appendix A. -/
@[expose] public section
def assign (v : Bits 64) (f : Fred) : FredMsr → Fred
def ofIndex (index : Bits 32) : Option FredMsr :=
def read (f : Fred) : FredMsr → Bits 64
def spec (reg : FredMsr) : MsrSpec :=
def valid (c : CpuModel) (v : Bits 64) : FredMsr → Bool
def write (reg : FredMsr) (v : Bits 64) : Sem Unit := do
end FredMsr
end X86.Insn
inductive FredMsr
module
namespace FredMsr
namespace X86.Insn
open Sem
public import X86.Delivery.FredDelivery
public import X86.Msr.MsrSpec
