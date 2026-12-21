-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ExecUnit
public import X86.Insn.General.Move
public import X86.Insn.General.Exchange
public import X86.Insn.General.StackInstr
public import X86.Insn.General.Arithmetic
public import X86.Insn.General.Shift
public import X86.Insn.General.BitOps
public import X86.Insn.General.Branch
public import X86.Insn.System.FarInstr
public import X86.Insn.General.StringInstr
public import X86.Insn.General.PortInstr
public import X86.Insn.System.FlagInstr
public import X86.Insn.General.SegmentInstr
public import X86.Insn.General.CacheInstr
public import X86.Insn.X87.X87Instr
public import X86.Insn.Simd.MmxMove
public import X86.Insn.Simd.SimdMove
public import X86.Insn.Simd.SimdInt
public import X86.Insn.Simd.SimdCompare
public import X86.Insn.Simd.SimdShuffle
public import X86.Insn.Simd.Opmask
public import X86.Insn.Simd.SimdFloat
public import X86.Insn.Simd.SimdMath
public import X86.Insn.Simd.SimdConvert
public import X86.Insn.Simd.Crypto
public import X86.Insn.Simd.Amx
public import X86.Insn.Xsave.StateInstr
public import X86.Insn.System.SystemInstr
public import X86.Insn.System.Privileged
public import X86.Insn.System.WaitInstr
public import X86.Insn.System.TsxInstr
public import X86.Insn.System.CetInstr
public import X86.Insn.System.UintrInstr
public import X86.Insn.System.VirtualMachine
public import X86.Insn.System.Confidential
public import X86.Syntax.Instr

/-! The meaning of an instruction, by family. -/

@[expose] public section
namespace X86
open Insn Sem

/-- The instruction may run where ENDBR is awaited. Each mode has its own ENDBR. Breakpoints may
replace its first byte, and an enclave may be resumed without it. SDM 1 18.3.4, 3D 41.2. -/
def Instr.isBranchTarget (r : Regs) : Instr → Bool
  | .cet .endbr64 => r.in64BitMode
  | .cet .endbr32 => !r.in64BitMode
