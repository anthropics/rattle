-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.System
public import X86.Syntax.X87Instr

/-! Every instruction the model decodes; a few only fault or get stuck. `add eax, [rbx]` is
`Instr.arithmetic (.alu .add .b32 (.inPlace (.reg (.low .rax) (.mem address))) .set)`. A constructor
is named by its mnemonic, by the stem that its mnemonics share, or in plain words. Its meaning is
one case of its family's `run`, after `Instr.dispatch` checks that its registers are enabled. -/

@[expose] public section
namespace X86
open Insn

inductive Instr
  /-- Data transfer, NOP and UD2. -/
  | move (i : Move)
  /-- Exchange, compare-and-exchange and atomic updates. -/
  | exchange (i : Exchange)
  /-- Pushes, pops and stack frames. -/
  | stack (i : StackInstr)
  /-- Binary and decimal arithmetic, logic and comparison. -/
  | arithmetic (i : Arithmetic)
  /-- Shifts and rotates. -/
  | shift (i : Shift)
  /-- Bit tests, scans, counts and fields, SETcc and CRC32. -/
  | bitOps (i : BitOps)
  /-- Near jumps, calls and returns. -/
  | branch (i : Branch)
  /-- Far transfers, software interrupts and system calls. -/
  | far (i : FarInstr)
  /-- String instructions. -/
  | string (i : StringInstr)
  /-- Input and output. -/
  | port (i : PortInstr)
  /-- Flag control. -/
  | flag (i : FlagInstr)
  /-- Segment registers and descriptors. -/
  | segment (i : SegmentInstr)
  /-- Fences, cache control and PAUSE. -/
  | cache (i : CacheInstr)
  /-- x87 instructions. -/
  | x87 (i : X87Instr)
