-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Msr.Masks

/-! The MSRs used on entry to the kernel: system-call targets, segment bases and the processor
number that RDTSCP returns. SDM 4 Table 2-2, APM 2 6.1 and A.2. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive SyscallMsr
  | star | lstar | cstar | fmask | sysenterCs | sysenterEsp | sysenterEip
  | fsBase | gsBase | kernelGsBase | tscAux

namespace SyscallMsr

def ofIndex (index : Bits 32) : Option SyscallMsr :=
  [(0x174#32, sysenterCs), (0x175#32, sysenterEsp), (0x176#32, sysenterEip),
   (0xC0000081#32, star), (0xC0000082#32, lstar), (0xC0000083#32, cstar), (0xC0000084#32, fmask),
   (0xC0000100#32, fsBase), (0xC0000101#32, gsBase), (0xC0000102#32, kernelGsBase),
   (0xC0000103#32, tscAux)].lookup index

def implemented (c : CpuModel) : SyscallMsr → Bool
  | tscAux => c.has .rdtscp || c.has .rdpid
  | _ => true

def read (r : Regs) : SyscallMsr → Bits 64
  | star => r.star.toBits
  | lstar => r.lstar
  | cstar => r.cstar
  | fmask => r.fmask
  | sysenterCs => Bits.zext 64 (r.sysenter.spare ++ r.sysenter.cs.toBits)
  | sysenterEsp => r.sysenter.rsp
  | sysenterEip => r.sysenter.rip
  | fsBase => r.fs.base
  | gsBase => r.gs.base
  | kernelGsBase => r.kernelGsBase
  | tscAux => Bits.zext 64 r.tscAux

/-- The value a register keeps when `v` is written. The SDM is unclear on STAR, CSTAR and FMASK,
and the APM on TSC_AUX. -/
def accept (v : Bits 64) : SyscallMsr → Sem (Bits 64)
