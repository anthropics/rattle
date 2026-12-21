-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Regs
public import X86.Base.Size

/-! The syntax of operands: the places an instruction names. `add eax, [rbx + 4*rcx + 8]` has size
`b32`, a register operand and an `Address`. The types say what kind of thing a position accepts:
a `RegMem` is never a constant, and only a `Reg .b8` can be a high byte. The decoder says which
values have an encoding. Many have none, such as RSP as an index, a 16-bit address relative to
RIP, a multiplication of byte lanes and the SSE form of an AVX-512 operation. -/

@[expose] public section
namespace X86.Insn

/-! ## Addresses -/

inductive Scale | x1 | x2 | x4 | x8

def Scale.shift : Scale → Nat
  | .x1 => 0
  | .x2 => 1
  | .x4 => 2
  | .x8 => 3

structure Index where
  reg : Gpr
  scale : Scale

inductive AddrOrigin
  /-- The address of the next instruction. -/
  | rip
  | regs (base : Option Gpr) (index : Option Index)

/-- `origin + disp`, truncated to `addressSize`, as an offset in segment `seg`. -/
structure Address where
  seg : Seg
  origin : AddrOrigin
  disp : Bits 64
  addressSize : Size16Up

/-- One address per lane of `index` (vector SIB addressing). -/
structure Vsib where
  seg : Seg
  base : Option Gpr
  index : VReg
  scale : Scale
  disp : Bits 64
  addressSize : Size16Up

/-! ## Integer operands -/

/-- The second byte of RAX, RCX, RDX or RBX. -/
inductive HighByte | ah | ch | dh | bh

inductive Reg : Size → Type
  | low {sz : Size} (r : Gpr) : Reg sz
  | high (r : HighByte) : Reg .b8

inductive RegMem (sz : Size)
  | reg (r : Reg sz)
  | mem (a : Address)

inductive RegImm (sz : Size)
  | reg (r : Reg sz)
  | imm (v : Bits sz.bits)

inductive RegMemImm (sz : Size)
  | reg (r : Reg sz)
  | mem (a : Address)
  | imm (v : Bits sz.bits)

/-- Two operands, at most one of them in memory. -/
inductive TwoOperands (sz : Size)
  | reg (left : Reg sz) (right : RegMemImm sz)
  | mem (left : Address) (right : RegImm sz)

/-- The LOCK prefix makes the update of a memory destination one indivisible step. -/
inductive Lock | unlocked | locked
  deriving DecidableEq

/-- An operand that is read and then written. -/
inductive RmwDest (sz : Size)
  | reg (r : Reg sz)
  | mem (lock : Lock) (a : Address)

/-- A destination and a source, at most one of them in memory. -/
inductive RmwOperands (sz : Size)
  | reg (dst : Reg sz) (src : RegMemImm sz)
  | mem (lock : Lock) (dst : Address) (src : RegImm sz)

/-- A result replaces the first source, or goes `into` a register, whose other bits it clears (APX's
new data destination). -/
inductive Ndd (Same Sources : Type)
  | inPlace (operands : Same)
  | into (dst : Gpr) (operands : Sources)

inductive ShiftCount
  | cl
  | imm (k : Bits 8)

/-- Every segment register but CS. -/
inductive LoadableSeg | es | ss | ds | fs | gs

inductive ControlReg | cr0 | cr2 | cr3 | cr4 | cr8

inductive Rep | none | rep | repne
  deriving DecidableEq

/-- Below and above compare unsigned numbers; less and greater compare signed ones. In order: O, NO,
B, AE, E, NE, BE, A, S, NS, P, NP, L, GE, LE, G. -/
inductive Cond
  | overflow | noOverflow | below | aboveOrEqual | equal | notEqual | belowOrEqual | above
  | negative | nonNegative | parityEven | parityOdd | less | greaterOrEqual | lessOrEqual | greater

/-! ## Vector operands -/

/-- The three generations of vector encoding: SSE, AVX and AVX-512. -/
inductive Encoding | legacy | vex | evex
  deriving DecidableEq

inductive VexLength | v128 | v256

inductive Length | v128 | v256 | v512
  deriving DecidableEq

/-- The value of VEX.L or EVEX.L'L. -/
abbrev Length.code : Length → Nat
  | .v128 => 0
