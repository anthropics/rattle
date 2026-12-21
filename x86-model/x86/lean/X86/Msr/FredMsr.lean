-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.FredDelivery
public import X86.Msr.MsrSpec

/-! The MSRs that configure FRED. SDM 3A 8.2.3, APM 2 Appendix A. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive FredMsr
  | config | stklvls
  | rsp (level : StackLevel)
  | ssp1 | ssp2 | ssp3

namespace FredMsr

def ofIndex (index : Bits 32) : Option FredMsr :=
  if index &&& ~~~3#32 == 0x1CC#32 then some (rsp (index.slice 0 2))
  else
    [(0x1D0#32, stklvls), (0x1D1#32, ssp1), (0x1D2#32, ssp2),
     (0x1D3#32, ssp3), (0x1D4#32, config)].lookup index

def read (f : Fred) : FredMsr → Bits 64
  | config => f.config.toBits
  | stklvls => f.stklvls
