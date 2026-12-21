-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Address
public import X86.Decode.Line

/-! What operands put in the fields of an instruction. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

inductive RegField
  | gpr (n : Nat)
  /-- SPL, BPL, SIL and DIL need REX; AH, CH, DH and BH exclude it. -/
  | withRex (n : Nat)
  | noRex (n : Nat)
  | vec (n : Nat)
  /-- A number written as is, with no further rule. -/
  | plain (n : Nat)

inductive RmField
  | inOpcode (r : RegField)
  | reg (r : RegField)
  | mem (origin : AddrOrigin) (disp : Bits 64) (sib : Bool)
  | vsib (base : Option Gpr) (index : Nat) (scale : Scale) (disp : Bits 64)

/-- What an operand asks of the rest of the instruction. -/
inductive Need
  | holds (c : When)
  | fails (c : When)
  | either (c d : When)
  | encoding (e : Encoding)
  | notEncoding (e : Encoding)
  /-- The MMX form of an opcode that also has an SSE form. The MMX form has no prefix. -/
  | mmx | notMmx
  | noRounding | tracked
  /-- The operand cannot be written. -/
  | impossible

structure Operands where
  /-- The size that prefix 66 selects. -/
  size : Option Size16To32
  addressSize : Option Size16Up
  seg : Option Seg
  rep : Option Rep
  /-- Added to the opcode. -/
  low : Nat
  (reg vvvv : Option RegField)
  rm : Option RmField
  length : Option Length
  rounding : Option Rounding
  mask : Option (Bits 3)
  (w lock noTrack zeroing broadcast nd : Bool)
  /-- The bits of opcode and ModRM that an x87 instruction records. -/
  recorded : Option (Bits 11)
  imm : List Byte
  needs : List Need

def blank : Operands :=
  { size := none, addressSize := none, seg := none, rep := none, low := 0, reg := none,
    vvvv := none, rm := none, length := none, rounding := none, mask := none, w := false,
    lock := false, noTrack := false, zeroing := false, broadcast := false, nd := false,
