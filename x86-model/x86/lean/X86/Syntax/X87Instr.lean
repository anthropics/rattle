















  /-- `opcode` is the encoding, which the unit records for exception handlers. -/
  /-- An alias of FSTP that accepts an empty stack. -/
  /-- FCOM, FICOM and their popping forms. -/
  /-- FCOMI and FUCOMI. -/
  /-- FCOMPP and FUCOMPP. -/
  /-- FLD, FILD and FBLD. -/
  /-- FST and FIST. -/
  /-- FSTP, FISTP and FBSTP. -/
  /-- To AX if no address is given. -/
  | arithSt0 (op : X87Op) (src : StMem ShortFormat)
  | arithSti (op : X87Op) (dst : StackPos) (after : Pop)
  | below | equal | belowOrEqual | unordered
  | extended | int64 | bcd
  | f2xm1 | fyl2x | fyl2xp1 | fpatan
  | fcmov (cond : X87Cond) (src : StackPos)
  | fcom (src : StMem ShortFormat) (after : Pop)
  | fcomi (kind : CompareKind) (src : StackPos) (after : Pop)
  | fcompp (kind : CompareKind)
  | ffree (target : StackPos) (after : Pop)
  | fincstp | fdecstp | fnop
  | fisttp (size : Size16Up) (dst : Address)
  | fld (src : StMem X87Format)
  | fldConst (c : X87Constant)
  | fldcw (src : Address)
  | fldenv (layout : X87Layout) (src : Address)
  | fninit | fnclex | fwait | feni | fdisi | fsetpm
  | fnsave (layout : X87Layout) (dst : Address)
  | fnstcw (dst : Address)
  | fnstenv (layout : X87Layout) (dst : Address)
  | fnstsw (dst : Option Address)
  | fprem (op : FpremOp)
  | frstor (layout : X87Layout) (src : Address)
  | fst (dst : StMem ShortFormat)
  | fstp (dst : StMem X87Format)
  | fstpnce (dst : StackPos)
  | ftst | fxam | fabs | fchs | fsqrt | frndint | fscale | fxtract
  | fucom (src : StackPos) (after : Pop)
  | fxch (other : StackPos)
  | mem (format : Format) (a : Address)
  | notBelow | notEqual | notBelowOrEqual | notUnordered
  | numeric (opcode : Bits 11) (i : X87Numeric)
  | reg (i : StackPos)
  | short (format : ShortFormat)
  | trigonometric (op : Trigonometric)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! x87 instructions. -/
/-- `fsubr` and `fdivr` swap the operands. -/
/-- Instructions that work on the stack. -/
/-- The flag conditions that FCMOV tests. `unordered` is PF. -/
/-- The memory formats that arithmetic accepts. -/
/-- The operand that an instruction names, beside the implied top of the stack. -/
/-- The quotient of FPREM is truncated, and that of FPREM1 rounded to nearest. -/
/-- The width of each field of a saved environment. -/
@[expose] public section
end X86.Insn
inductive FpremOp | fprem | fprem1
inductive Pop | keep | pop
inductive ShortFormat | single | double | int16 | int32
inductive StMem (Format : Type)
inductive Trigonometric | fsin | fcos | fsincos | fptan
inductive X87Cond
inductive X87Constant | fldz | fld1 | fldpi | fldl2t | fldl2e | fldlg2 | fldln2
inductive X87Format
inductive X87Instr
inductive X87Layout | b16 | b32
inductive X87Numeric
inductive X87Op | fadd | fmul | fsub | fsubr | fdiv | fdivr
module
namespace X86.Insn
public import X86.Syntax.Simd
