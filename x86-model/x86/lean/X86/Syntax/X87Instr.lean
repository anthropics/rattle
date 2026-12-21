-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Simd

/-! x87 instructions. -/

@[expose] public section
namespace X86.Insn

/-- The memory formats that arithmetic accepts. -/
inductive ShortFormat | single | double | int16 | int32

inductive X87Format
  | short (format : ShortFormat)
  | extended | int64 | bcd

/-- The operand that an instruction names, beside the implied top of the stack. -/
inductive StMem (Format : Type)
  | reg (i : StackPos)
  | mem (format : Format) (a : Address)

inductive Pop | keep | pop

/-- `fsubr` and `fdivr` swap the operands. -/
inductive X87Op | fadd | fmul | fsub | fsubr | fdiv | fdivr

inductive X87Constant | fldz | fld1 | fldpi | fldl2t | fldl2e | fldlg2 | fldln2

/-- The quotient of FPREM is truncated, and that of FPREM1 rounded to nearest. -/
inductive FpremOp | fprem | fprem1

/-- The flag conditions that FCMOV tests. `unordered` is PF. -/
inductive X87Cond
  | below | equal | belowOrEqual | unordered
  | notBelow | notEqual | notBelowOrEqual | notUnordered

inductive Trigonometric | fsin | fcos | fsincos | fptan

/-- Instructions that work on the stack. -/
inductive X87Numeric
  /-- FLD, FILD and FBLD. -/
  | fld (src : StMem X87Format)
