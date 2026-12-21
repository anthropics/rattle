






















































  /-- One lane read from memory and used in every lane. -/
  /-- Round and report exceptions as MXCSR says. -/
  /-- Round as MXCSR says and record exceptions as if all were masked. It has no encoding. -/
  /-- Round as MXCSR says and suppress all exceptions. -/
  /-- Round by `mode` and report nothing. -/
  /-- RSP, written as usual but possibly read as any value. AMD erratum 1513. -/
  /-- The address of the next instruction. -/
  addressSize : Size16Up
  addressSize : Size16Up
  base : Option Gpr
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  disp : Bits 64
  disp : Bits 64
  dst : KReg
  index : VReg
  left : VReg
  length : Length
  mask : Option Writemask
  origin : AddrOrigin
  reg : Gpr
  right : Last
  scale : Scale
  scale : Scale
  seg : Seg
  seg : Seg
  | .v128 => 0
  | .v256 => 1
  | .v512 => 2
  | .x1 => 0
  | .x2 => 1
  | .x4 => 2
  | .x8 => 3
  | anyRsp
  | broadcast (a : Address)
  | broadcast (a : Address)
  | cl
  | evex (length : Length) (dst left : VReg) (right : VecMem)
  | evex (length : Length) (mask : Mask)
  | evex (length : Length) (masking : Masking) (dst : VReg) (src : Last)
  | evex (length : Length) (masking : Masking) (dst left : VReg) (right : Last)
  | evex (mask : Mask)
  | evex (mask : Mask) (dst left : VReg) (src : Source)
  | evex (masking : Masking) (dst left : VReg) (right : Last)
  | evex (src : FloatScalar)
  | high (r : HighByte) : Reg .b8
  | imm (k : Bits 8)
  | imm (v : Bits sz.bits)
  | imm (v : Bits sz.bits)
  | inPlace (operands : Same)
  | into (dst : Gpr) (operands : Sources)
  | legacy
  | legacy
  | legacy (dst : VReg) (right : VecMem)
  | legacy (dst : VReg) (right : VecMem)
  | legacy (dst : VReg) (right : VecMem)
  | legacy (dst : VReg) (src : Source)
  | legacy (dst : VReg) (src : VecMem)
  | legacy (src : VecMem)
  | low {sz : Size} (r : Gpr) : Reg sz
  | masked
  | mem (a : Address)
  | mem (a : Address)
  | mem (a : Address)
  | mem (a : Address)
  | mem (a : Address)
  | mem (a : Address)
  | mem (a : Address)
  | mem (a : Address)
  | mem (form : VecForm (Option Writemask)) (dst : Address) (src : VReg)
  | mem (left : Address) (right : RegImm sz)
  | mem (lock : Lock) (a : Address)
  | mem (lock : Lock) (dst : Address) (src : RegImm sz)
  | merge (k : Writemask)
  | mmx (dst : MReg) (src : MmxMem)
  | mxcsr
  | negative | nonNegative | parityEven | parityOdd | less | greaterOrEqual | lessOrEqual | greater
  | none
  | overflow | noOverflow | below | aboveOrEqual | equal | notEqual | belowOrEqual | above
  | reg (dst : Reg sz) (src : RegMemImm sz)
  | reg (form : VecForm Masking) (dst src : VReg)
  | reg (left : Reg sz) (right : RegMemImm sz)
  | reg (m : MReg)
  | reg (r : Gpr)
  | reg (r : Reg sz)
  | reg (r : Reg sz)
  | reg (r : Reg sz)
  | reg (r : Reg sz)
  | reg (rounding : Rounding) (v : VReg)
  | reg (rounding : Rounding) (v : VReg)
  | reg (v : VReg)
  | reg (v : VReg)
  | regs (base : Option Gpr) (index : Option Index)
  | rip
  | sae
  | static (mode : RoundMode)
  | vec (operands : Operands)
  | vex
  | vex (dst left : VReg) (right : VecMem)
  | vex (dst left : VReg) (src : Source)
  | vex (length : VexLength)
  | vex (length : VexLength) (dst : VReg) (src : VecMem)
  | vex (length : VexLength) (dst left : VReg) (right : VecMem)
  | vex (length : VexLength) (dst left : VReg) (right : VecMem)
  | vex (src : VecMem)
  | zero (k : Writemask)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Addresses -/
/-! ## Integer operands -/
/-! ## Vector operands -/
/-! In the shapes below `Last` is the last source of the EVEX form, `length` is that of the widest
/-! The syntax of operands: the places an instruction names. `add eax, [rbx + 4*rcx + 8]` has size
/-- `origin + disp`, truncated to `addressSize`, as an offset in segment `seg`. -/
/-- A destination and a source, at most one of them in memory. -/
/-- A mask register that can select lanes: any but K0. -/
/-- A result of one bit per lane; lanes outside `mask` give zero. -/
/-- A result replaces the first source, or goes `into` a register, whose other bits it clears (APX's
/-- A source put into part of a 128-bit vector; the rest comes from `left`. -/
/-- A vector source with a destination in a register or memory. -/
/-- An aligned move faults unless its address is a multiple of its size. -/
/-- An encoding with its length. `Mask` is the masking the instruction accepts. -/
/-- An operand that is read and then written. -/
/-- An operation on the lowest lane; the other lanes come from `left`. -/
/-- Below and above compare unsigned numbers; less and greater compare signed ones. In order: O, NO,
/-- Every segment register but CS. -/
/-- Lanes whose bit in `k` is clear keep their old value or become zero. -/
/-- One address per lane of `index` (vector SIB addressing). -/
/-- One source. -/
/-- Operands of an instruction that also has a 64-bit MMX form. -/
/-- The encoding of an instruction on one lane. -/
/-- The integer side of a vector move. A write to a register clears its other bits. -/
/-- The last source of an AVX-512 floating-point instruction. Only a register sets rounding. -/
/-- The LOCK prefix makes the update of a memory destination one indivisible step. -/
/-- The low or high half of a value, or the end that a bit scan starts from. -/
/-- The lowest lane as a source, when the result does not go to a vector. -/
/-- The second byte of RAX, RCX, RDX or RBX. -/
/-- The three generations of vector encoding: SSE, AVX and AVX-512. -/
/-- The value of VEX.L or EVEX.L'L. -/
/-- Two operands, at most one of them in memory. -/
/-- Two sources, for instructions that take no mask. -/
/-- Two sources. In SSE `dst` is also the left source. -/
@[expose] public section
`b32`, a register operand and an `Address`. The types say what kind of thing a position accepts:
a `RegMem` is never a constant, and only a `Reg .b8` can be a high byte. The decoder says which
abbrev Length.code : Length → Nat
B, AE, E, NE, BE, A, S, NS, P, NP, L, GE, LE, G. -/
def Scale.shift : Scale → Nat
end X86.Insn
inductive AddrOrigin
inductive Alignment | unaligned | aligned
inductive Cond
inductive ControlReg | cr0 | cr2 | cr3 | cr4 | cr8
inductive Encoding | legacy | vex | evex
inductive FloatScalar
inductive FloatSource
inductive GprMem
inductive Half | low | high
inductive HighByte | ah | ch | dh | bh
inductive Length | v128 | v256 | v512
inductive LoadableSeg | es | ss | ds | fs | gs
inductive Lock | unlocked | locked
inductive Masking
inductive Merged (Mask Source : Type)
inductive MmxMem
inductive Ndd (Same Sources : Type)
inductive OrMmx (Operands : Type)
inductive Packed (Last : Type)
inductive Reg : Size → Type
inductive RegImm (sz : Size)
inductive RegMem (sz : Size)
inductive RegMemImm (sz : Size)
inductive Rep | none | rep | repne
inductive RmwDest (sz : Size)
inductive RmwOperands (sz : Size)
inductive Rounding
inductive Scalar (Last : Type)
inductive ScalarForm (Mask : Type)
inductive ScalarSource
inductive Scale | x1 | x2 | x4 | x8
inductive ShiftCount
inductive TwoOperands (sz : Size)
inductive Unary (Last : Type)
inductive Unmasked
inductive VecDest
inductive VecForm (Mask : Type)
inductive VecMem
inductive VecSource
inductive VexLength | v128 | v256
inductive Writemask | k1 | k2 | k3 | k4 | k5 | k6 | k7
module
namespace X86.Insn
new data destination). -/
operand, and `dst` may also be read. A shape applied to `Empty` has no EVEX form. -/
public import X86.Base.Size
public import X86.State.Regs
RIP, a multiplication of byte lanes and the SSE form of an AVX-512 operation. -/
structure Address where
structure Index where
structure MaskOperands (Last : Type) where
structure Vsib where
values have an encoding. Many have none, such as RSP as an index, a 16-bit address relative to
