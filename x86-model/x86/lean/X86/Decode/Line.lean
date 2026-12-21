-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.DecodeM
public import X86.Syntax.Instr

/-! An opcode map is a list of lines. A line names opcodes as the manuals write them (`0x0F38F9`),
the conditions that select it, and how to read the instruction. The first line that fits is used.
Comments give the mnemonics; PADDB also stands for VPADDB. -/

@[expose] public section
namespace X86.Decode
open Insn

inductive WBit
  | wig | w0 | w1
  /-- W is ignored outside 64-bit mode. -/
  | size32 | size64
  deriving DecidableEq

inductive When
  | mandatory (p : MandatoryPrefix)
  /-- Neither F2 nor F3. -/
  | noRep
  | w (bit : WBit)
  | rexB | locked | rex2 | noRex2 | apx
  /-- The `reg` field extends the opcode. -/
  | digit (n : Nat)
  /-- The whole ModRM byte extends the opcode. -/
  | modrm (byte : Nat)
  | register | memory
  | only64 | not64
  | lengthIn (lengths : List Length)
  | has (f : Feature)
  /-- The feature is needed for vectors shorter than 512 bits. -/
  | hasUnless512 (f : Feature)
  | avx10v2
  /-- The part of AVX10.2 that also has a feature of its own. -/
  | avx10Aux
  | amd | intel
  deriving DecidableEq

def WBit.holds : WBit → DecodeM Bool
  | .wig => pure true
  | .w0 => do return !(← DecodeM.head).w
  | .w1 => do return (← DecodeM.head).w
  | .size32 => do return !(← DecodeM.operand64)
  | .size64 => DecodeM.operand64

def When.holds : When → DecodeM Bool
  | .mandatory p => do return (← DecodeM.head).mandatory == p
  | .noRep => do return (← DecodeM.head).rep == .none
  | .w bit => bit.holds
  | .rexB => do return (← DecodeM.head).b != 0
  | .locked => do return (← DecodeM.head).lock
  | .rex2 => do return (← DecodeM.head).rex2
  | .noRex2 => do return !(← DecodeM.head).rex2
  | .apx => do return (← DecodeM.dialect).apx
  | .digit n => do return regOf (← DecodeM.modrm) == n
  | .modrm byte => do return (← DecodeM.modrm).toNat == byte
  | .register => DecodeM.isRegister
  | .memory => do return !(← DecodeM.isRegister)
  | .only64 => DecodeM.in64BitMode
  | .not64 => do return !(← DecodeM.in64BitMode)
  | .lengthIn lengths => do return (lengths.map Length.code).contains (← DecodeM.lengthCode)
  | .has f => DecodeM.has f
  | .hasUnless512 f => do return (← DecodeM.lengthCode) == 2 || (← DecodeM.has f)
  | .avx10v2 => do return 2 ≤ᵇ (← DecodeM.dialect).cpu.avx10Version
  | .avx10Aux => do
    let cpu := (← DecodeM.dialect).cpu
    pure (2 ≤ᵇ cpu.avx10Version || (cpu.has .avx10 && cpu.has .avx10Aux))
  | .amd => DecodeM.amd
  | .intel => do return !(← DecodeM.amd)

/-- One encoding of a line. -/
structure Variant where
  encoding : Encoding
  conditions : List When
  tuple : TupleType

/-- The `count` opcodes from `first`, their encodings and how their operands are read. -/
structure Line where
  (first count : Nat)
  variants : List Variant
  read : DecodeM Instr

def given (conditions : List When) (l : Line) : Line :=
  { l with variants := l.variants.map fun (v : Variant) =>
      { v with conditions := conditions ++ v.conditions } }

/-- A line that only some processors accept, or that the manuals leave open. -/
def lenient (d : Choice) (l : Line) : Line :=
  { l with read := do
      DecodeM.mayReject d
      l.read }

/-- A line that processors accept, though a manual reserves it. -/
def reserved (d : Choice) (l : Line) : Line :=
  { l with read := do
      DecodeM.reservedIf d true
      l.read }

/-! ## Legacy opcodes -/
