-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec

/-! The MSRs of control-flow enforcement. SDM 4 Table 2-2, APM 2 18.12. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive CetMsr
  | uCet | sCet | isstAddr
  | plSsp (level : Bits 2)

namespace CetMsr

def ofIndex (index : Bits 32) : Option CetMsr :=
  if index &&& ~~~3#32 == 0x6A4#32 then some (plSsp (index.slice 0 2))
  else [(0x6A0#32, uCet), (0x6A2#32, sCet), (0x6A8#32, isstAddr)].lookup index

def implemented (c : CpuModel) : CetMsr → Bool
  | uCet | sCet => c.has .cetSs || c.has .cetIbt
  | isstAddr => c.has .cetSs
  | plSsp level => c.has .cetSs || (c.has .fred && level == ring0)

def read (x : Cet) : CetMsr → Bits 64
  | uCet => x.user.toBits
  | sCet => x.kernel.toBits
  | isstAddr => x.isstAddr
