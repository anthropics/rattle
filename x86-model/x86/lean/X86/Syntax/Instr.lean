




  /-- AMX tiles. -/
  /-- Binary and decimal arithmetic, logic and comparison. -/
  /-- Bit tests, scans, counts and fields, SETcc and CRC32. -/
  /-- Comparison of integer lanes and strings. -/
  /-- Control-flow enforcement. -/
  /-- Conversion between number formats. -/
  /-- CPUID, clocks, counters, random numbers, system registers open to user code, PTWRITE, RSM. -/
  /-- Cryptography. -/
  /-- Data transfer, NOP and UD2. -/
  /-- Enclaves, trusted launch, memory encryption and wrapped keys. -/
  /-- Exchange, compare-and-exchange and atomic updates. -/
  /-- Far transfers, software interrupts and system calls. -/
  /-- Fences, cache control and PAUSE. -/
  /-- Flag control. -/
  /-- Floating-point arithmetic and comparison. -/
  /-- Input and output. -/
  /-- Instructions of SVM, AMD's virtual-machine extension. -/
  /-- Instructions of VMX, Intel's virtual-machine extension. -/
  /-- Instructions that run only at privilege level 0. -/
  /-- Integer arithmetic and logic on lanes. -/
  /-- Managing x87 and vector state. -/
  /-- Mask registers. -/
  /-- MMX moves. -/
  /-- Near jumps, calls and returns. -/
  /-- Pushes, pops and stack frames. -/
  /-- Rearranging lanes. -/
  /-- Rounding, scaling, decomposition, selection, classification and estimates of floats. -/
  /-- Segment registers and descriptors. -/
  /-- Shifts and rotates. -/
  /-- String instructions. -/
  /-- Transactions. -/
  /-- User interrupts. -/
  /-- Vector moves, widening and narrowing, gathers and scatters. -/
  /-- Waiting for a store, an interrupt or a time. -/
  /-- x87 instructions. -/
  | amx (i : Amx)
  | arithmetic (i : Arithmetic)
  | bitOps (i : BitOps)
  | branch (i : Branch)
  | cache (i : CacheInstr)
  | cet (i : CetInstr)
  | confidential (i : Confidential)
  | crypto (i : Crypto)
  | exchange (i : Exchange)
  | far (i : FarInstr)
  | flag (i : FlagInstr)
  | mmxMove (i : MmxMove)
  | move (i : Move)
  | opmask (i : Opmask)
  | port (i : PortInstr)
  | privileged (i : Privileged)
  | segment (i : SegmentInstr)
  | shift (i : Shift)
  | simdCompare (i : SimdCompare)
  | simdConvert (i : SimdConvert)
  | simdFloat (i : SimdFloat)
  | simdInt (i : SimdInt)
  | simdMath (i : SimdMath)
  | simdMove (i : SimdMove)
  | simdShuffle (i : SimdShuffle)
  | stack (i : StackInstr)
  | state (i : StateInstr)
  | string (i : StringInstr)
  | svm (i : SvmOp)
  | system (i : SystemInstr)
  | tsx (i : TsxInstr)
  | uintr (i : UintrInstr)
  | vmx (i : VmxOp)
  | wait (i : WaitInstr)
  | x87 (i : X87Instr)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Every instruction the model decodes; a few only fault or get stuck. `add eax, [rbx]` is
@[expose] public section
`Instr.arithmetic (.alu .add .b32 (.inPlace (.reg (.low .rax) (.mem address))) .set)`. A constructor
end X86
inductive Instr
is named by its mnemonic, by the stem that its mnemonics share, or in plain words. Its meaning is
module
namespace X86
one case of its family's `run`, after `Instr.dispatch` checks that its registers are enabled. -/
open Insn
public import X86.Syntax.System
public import X86.Syntax.X87Instr
