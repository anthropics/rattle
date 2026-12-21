







    (r.gpr.get .rax).slice 0 32 == eresume && r.inUserMode && !r.cr0.ts
  i.dispatch
  i.exec
  i.unit.enter
  when (!i.isBranchTarget (← regs)) checkEndbranch
  | .amx i => i.run
  | .arithmetic i => i.run
  | .bitOps i => i.run
  | .branch i => i.run
  | .cache i => i.run
  | .cet .endbr32 => !r.in64BitMode
  | .cet .endbr64 => r.in64BitMode
  | .cet i => i.run
  | .confidential .enclu =>
  | .confidential i => i.run
  | .crypto i => i.run
  | .exchange i => i.run
  | .far .int3 | .far .int1 => true
  | .far i => i.run
  | .flag i => i.run
  | .mmxMove i => i.run
  | .move i => i.run
  | .opmask i => i.run
  | .port i => i.run
  | .privileged i => i.run
  | .segment i => i.run
  | .shift i => i.run
  | .simdCompare i => i.run
  | .simdConvert i => i.run
  | .simdFloat i => i.run
  | .simdInt i => i.run
  | .simdMath i => i.run
  | .simdMove i => i.run
  | .simdShuffle i => i.run
  | .stack i => i.run
  | .state i => i.run
  | .string i => i.run
  | .svm i => i.run
  | .system i => i.run
  | .tsx i => i.run
  | .uintr i => i.run
  | .vmx i => i.run
  | .wait i => i.run
  | .x87 i => i.run
  | _ => false
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The meaning of an instruction, by family. -/
/-- Check that the x87, vector, mask or tile registers are enabled, then execute. -/
/-- The instruction may run where ENDBR is awaited. Each mode has its own ENDBR. Breakpoints may
@[expose] public section
def Instr.dispatch (i : Instr) : Sem Unit := do
def Instr.exec : Instr → Sem Unit
def Instr.isBranchTarget (r : Regs) : Instr → Bool
def Instr.run (i : Instr) : Sem Unit := do
end X86
module
namespace X86
open Insn Sem
public import X86.Insn.ExecUnit
public import X86.Insn.General.Arithmetic
public import X86.Insn.General.BitOps
public import X86.Insn.General.Branch
public import X86.Insn.General.CacheInstr
public import X86.Insn.General.Exchange
public import X86.Insn.General.Move
public import X86.Insn.General.PortInstr
public import X86.Insn.General.SegmentInstr
public import X86.Insn.General.Shift
public import X86.Insn.General.StackInstr
public import X86.Insn.General.StringInstr
public import X86.Insn.Simd.Amx
public import X86.Insn.Simd.Crypto
public import X86.Insn.Simd.MmxMove
public import X86.Insn.Simd.Opmask
public import X86.Insn.Simd.SimdCompare
public import X86.Insn.Simd.SimdConvert
public import X86.Insn.Simd.SimdFloat
public import X86.Insn.Simd.SimdInt
public import X86.Insn.Simd.SimdMath
public import X86.Insn.Simd.SimdMove
public import X86.Insn.Simd.SimdShuffle
public import X86.Insn.System.CetInstr
public import X86.Insn.System.Confidential
public import X86.Insn.System.FarInstr
public import X86.Insn.System.FlagInstr
public import X86.Insn.System.Privileged
public import X86.Insn.System.SystemInstr
public import X86.Insn.System.TsxInstr
public import X86.Insn.System.UintrInstr
public import X86.Insn.System.VirtualMachine
public import X86.Insn.System.WaitInstr
public import X86.Insn.X87.X87Instr
public import X86.Insn.Xsave.StateInstr
public import X86.Syntax.Instr
replace its first byte, and an enclave may be resumed without it. SDM 1 18.3.4, 3D 41.2. -/
