













    dropUnused v high32
    gpIf (← showsIf .syscallMsrHalfCounts (v.slice 0 32 != 0#32))
    if ← quirk .msrBitsReserved then pure v else requireCanonical v
    if ← quirk .sysenterLegacyOnly then dropUnused v high32 else requireCanonical v
    let unusual ← showsIf .syscallMsrHalfCounts (v &&& high32 != 0#64)
    mayGpIf (!(← cpu).canonical v)
    mayGpIf (v &&& high32 != 0#64)
    mayGpIf unusual
    pure (if unusual then v else v &&& ~~~high32)
    pure (if ← showsIf .sysenterCsNarrow (v >>> 16 != 0#64) then v &&& bitsBelow 16 else v)
    pure v
    { r with sysenter.cs := .ofBits (v.slice 0 16), sysenter.spare := v.slice 16 16 }
   (0xC0000081#32, star), (0xC0000082#32, lstar), (0xC0000083#32, cstar), (0xC0000084#32, fmask),
   (0xC0000100#32, fsBase), (0xC0000101#32, gsBase), (0xC0000102#32, kernelGsBase),
   (0xC0000103#32, tscAux)].lookup index
  [(0x174#32, sysenterCs), (0x175#32, sysenterEsp), (0x176#32, sysenterEip),
  let kept ← reg.accept v
  modifyRegs fun r => reg.assign kept r
  | .fsBase | .gsBase | .kernelGsBase => unlessShown .segmentBaseWriteKeepsBuffer serialize
  | _ => serialize
  | _ => true
  | cstar => do
  | cstar => r.cstar
  | cstar => { r with cstar := v }
  | fmask => do
  | fmask => r.fmask
  | fmask => { r with fmask := v }
  | fsBase => r.fs.base
  | fsBase => { r with fs.base := v }
  | fsBase | gsBase | kernelGsBase | tscAux
  | gsBase => r.gs.base
  | gsBase => { r with gs.base := v }
  | kernelGsBase => r.kernelGsBase
  | kernelGsBase => { r with kernelGsBase := v }
  | lstar => r.lstar
  | lstar => { r with lstar := v }
  | lstar | fsBase | gsBase | kernelGsBase => requireCanonical v
  | star => do
  | star => r.star.toBits
  | star => { r with star := .ofBits v }
  | star | lstar | cstar | fmask | sysenterCs | sysenterEsp | sysenterEip
  | sysenterCs =>
  | sysenterCs => Bits.zext 64 (r.sysenter.spare ++ r.sysenter.cs.toBits)
  | sysenterCs => do
  | sysenterEip => r.sysenter.rip
  | sysenterEip => { r with sysenter.rip := v }
  | sysenterEsp => r.sysenter.rsp
  | sysenterEsp => { r with sysenter.rsp := v }
  | sysenterEsp | sysenterEip => do
  | tscAux => Bits.zext 64 r.tscAux
  | tscAux => c.has .rdtscp || c.has .rdpid
  | tscAux => do
  | tscAux => { r with tscAux := Bits.zext 32 v }
  ⟨(reg.implemented ·), fun r => pure (reg.read r), reg.write, false, reg.afterWrite⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The MSRs used on entry to the kernel: system-call targets, segment bases and the processor
/-- The value a register keeps when `v` is written. The SDM is unclear on STAR, CSTAR and FMASK,
@[expose] public section
and the APM on TSC_AUX. -/
def accept (v : Bits 64) : SyscallMsr → Sem (Bits 64)
def afterWrite : SyscallMsr → Sem Unit
def assign (v : Bits 64) (r : Regs) : SyscallMsr → Regs
def implemented (c : CpuModel) : SyscallMsr → Bool
def ofIndex (index : Bits 32) : Option SyscallMsr :=
def read (r : Regs) : SyscallMsr → Bits 64
def spec (reg : SyscallMsr) : MsrSpec :=
def write (reg : SyscallMsr) (v : Bits 64) : Sem Unit := do
end SyscallMsr
end X86.Insn
inductive SyscallMsr
module
namespace SyscallMsr
namespace X86.Insn
number that RDTSCP returns. SDM 4 Table 2-2, APM 2 6.1 and A.2. -/
open Sem
public import X86.Msr.Masks
public import X86.Msr.MsrSpec
