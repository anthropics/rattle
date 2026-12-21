-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Map.Move
public import X86.Encode.Map.Exchange
public import X86.Encode.Map.StackInstr
public import X86.Encode.Map.Arithmetic
public import X86.Encode.Map.Shift
public import X86.Encode.Map.BitOps
public import X86.Encode.Map.Branch
public import X86.Encode.Map.FarInstr
public import X86.Encode.Map.StringInstr
public import X86.Encode.Map.PortInstr
public import X86.Encode.Map.FlagInstr
public import X86.Encode.Map.SegmentInstr
public import X86.Encode.Map.CacheInstr
public import X86.Encode.Map.X87Instr
public import X86.Encode.Map.MmxMove
public import X86.Encode.Map.SimdMove
public import X86.Encode.Map.SimdInt
public import X86.Encode.Map.SimdCompare
public import X86.Encode.Map.SimdShuffle
public import X86.Encode.Map.Opmask
public import X86.Encode.Map.SimdFloat
public import X86.Encode.Map.SimdMath
public import X86.Encode.Map.SimdConvert
public import X86.Encode.Map.Crypto
public import X86.Encode.Map.Amx
public import X86.Encode.Map.StateInstr
public import X86.Encode.Map.SystemInstr
public import X86.Encode.Map.Privileged
public import X86.Encode.Map.WaitInstr
public import X86.Encode.Map.TsxInstr
public import X86.Encode.Map.CetInstr
public import X86.Encode.Map.UintrInstr
public import X86.Encode.Map.Virtualization
public import X86.Encode.Map.Confidential

/-! From an instruction to bytes: `add rax, rcx` is `48 01 C8`. -/

@[expose] public section
namespace X86
namespace Encode
open Insn Decode

/-- The ways to write an instruction: one form for each decoder line that reads it, except a few
aliases that the encoder never writes. Among forms of equal length `encode` takes the first. -/
def forms : Instr → List Form
  | .move i => moveForms i
  | .exchange i => exchangeForms i
  | .stack i => stackForms i
  | .arithmetic i => arithmeticForms i
  | .shift i => shiftForms i
  | .bitOps i => bitOpsForms i
  | .branch i => branchForms i
  | .far i => farForms i
  | .string i => stringForms i
  | .port i => portForms i
  | .flag i => flagForms i
  | .segment i => segmentForms i
  | .cache i => cacheForms i
