-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Portable
public import X86Demo.Output
public import X86User.Correct

/-! A compiler from expressions to Linux programs that compute and print their values. -/

@[expose] public section
namespace X86.Demo
open User Linux

/-! ## The language -/

inductive UnOp | neg | not
inductive BinOp | add | sub | mul | and | or | xor

inductive Expr
  | const (n : Int64)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (left right : Expr)

def UnOp.eval : UnOp → Int64 → Int64
  | neg => (-·)
  | not => (~~~·)

def BinOp.eval : BinOp → Int64 → Int64 → Int64
  | add => (· + ·)
  | sub => (· - ·)
  | mul => (· * ·)
  | and => (· &&& ·)
  | or => (· ||| ·)
  | xor => (· ^^^ ·)

def Expr.eval : Expr → Int64
  | const n => n
  | un op e => op.eval e.eval
  | bin op left right => op.eval left.eval right.eval

/-! ## Instructions -/

abbrev Code := List Instr

/-- Bytes that every 64-bit processor decodes alike. All that the compiler emits has them. -/
def assemble (code : Code) : List Byte :=
  code.flatMap fun i => (encodePortably (Encode.baseline .long64 []) i).getD []

def codeSize (code : Code) : U64 := .ofNat 64 (assemble code).length

def alu (op : Insn.AluOp) (dst src : Gpr) : Instr :=
  .arithmetic (.alu op .b64 (.inPlace (.reg (.low dst) (.reg (.low src)))) .set)

def UnOp.instr (r : Gpr) : UnOp → Instr
  | neg => .arithmetic (.unary .neg .b64 (.inPlace (.reg (.low r))) .set)
  | not => .arithmetic (.not .b64 (.inPlace (.reg (.low r))))

def BinOp.instr (dst src : Gpr) : BinOp → Instr
  | add => alu .add dst src
  | sub => alu .sub dst src
  | mul => .arithmetic (.imul .b64 (.inPlace dst) (.reg (.low src)) .set)
  | and => alu .and dst src
  | or => alu .or dst src
  | xor => alu .xor dst src

def mov (dst src : Gpr) : Instr := .move (.mov .b64 (.reg (.low dst) (.reg (.low src))))
def movImm (dst : Gpr) (n : U64) : Instr := .move (.mov .b64 (.reg (.low dst) (.imm n)))
def div (src : Gpr) : Instr := .arithmetic (.div .unsigned .b64 (.reg (.low src)) .set)
def test (r : Gpr) : Instr := .arithmetic (.test .b64 (.reg (.low r)) (.reg (.low r)))
def push (r : Gpr) : Instr := .stack (.push .b64 (.reg (.low r)))
def pop (r : Gpr) : Instr := .stack (.pop .b64 (.reg (.low r)))
def jumpIf (cond : Insn.Cond) (offset : U64) : Instr := .branch (.jcc cond .b64 offset)
def syscall : Instr := .far .syscall

def ifNegative (r : Gpr) (body : Code) : Code :=
  [test r, jumpIf .nonNegative (codeSize body)] ++ body

/-- For short bodies, where the jump back takes two bytes. -/
def repeatUntilZero (r : Gpr) (body : Code) : Code :=
  let loop := body ++ [test r]
  loop ++ [jumpIf .notEqual (-(codeSize loop + 2))]

/-! ## The compiler -/

open Gpr

/-- Leaves the value in `rax`. -/
def Expr.code : Expr → Code
  | const n => [movImm rax n.toBitVec]
  | un op e => e.code ++ [op.instr rax]
  | bin op left right => right.code ++ [push rax] ++ left.code ++ [pop rcx, op.instr rax rcx]
