-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Msr.XsaveOffsets

/-! The MSRs that enable and disable state components. SDM 1 13.3 and 13.14. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive XsaveMsr | xss | xfd | xfdErr

namespace XsaveMsr

def ofIndex (index : Bits 32) : Option XsaveMsr :=
  [(0x1C4#32, xfd), (0x1C5#32, xfdErr), (0xDA0#32, xss)].lookup index

def implemented (c : CpuModel) : XsaveMsr → Bool
  | xss => c.has .xsaves
  | xfd | xfdErr => c.has .xfd

def read (r : Regs) : XsaveMsr → Bits 64
  | xss => r.xss
  | xfd => r.xfd
  | xfdErr => r.xfdErr

/-- The manuals describe disabling for tile data only. -/
def admit (c : CpuModel) (v : Bits 64) : XsaveMsr → Sem Unit
