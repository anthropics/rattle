










































      DecodeM.mayReject d
      DecodeM.reservedIf d true
      l.read }
      l.read }
      { v with conditions := conditions ++ v.conditions } }
    (read : DecodeM Instr) : Line :=
    (t : TupleType) :
    DecodeM.require (!(← DecodeM.hasEmbeddedRounding))
    Encodings :=
    let cpu := (← DecodeM.dialect).cpu
    pure (2 ≤ᵇ cpu.avx10Version || (cpu.has .avx10 && cpu.has .avx10Aux))
    read
  (first count : Nat)
  /-- Neither F2 nor F3. -/
  /-- The `reg` field extends the opcode. -/
  /-- The feature is needed for vectors shorter than 512 bits. -/
  /-- The part of AVX10.2 that also has a feature of its own. -/
  /-- The whole ModRM byte extends the opcode. -/
  /-- W is ignored outside 64-bit mode. -/
  conditions : List When
  deriving DecidableEq
  deriving DecidableEq
  encoding : Encoding
  fun p => (e p).map fun (v : Variant) => { v with conditions := v.conditions ++ [c] }
  fun p => [⟨e, [.mandatory p, .w bit, .lengthIn lengths] ++ needs.map .has, t⟩]
  fun p => vex128 needs bit p ++ needing .apx (variant .evex [.v128] needs bit .unscaled) p
  map4 first count (.noRep :: .has .apxNciNddNf :: conditions)
  needing c (variant .evex [.v128, .v256, .v512] [] bit t)
  read : DecodeM Instr
  tuple : TupleType
  variant .evex lengths (.avx512f :: needs)
  variant .vex [.v128, .v256] needs bit .unscaled
  variant .vex [.v128] needs bit .unscaled
  variant .vex [.v256] needs bit .unscaled
  variants : List Variant
  vector p code [evexWhen .avx10v2 .w0 (.full 2)] do
  vectors p code 1
  withVl (evexAt [.v128, .v256, .v512] needs bit t)
  withVl (evexAt [.v256, .v512] needs bit t)
  { l with read := do
  { l with read := do
  { l with variants := l.variants.map fun (v : Variant) =>
  | .amd => DecodeM.amd
  | .apx => do return (← DecodeM.dialect).apx
  | .avx10Aux => do
  | .avx10v2 => do return 2 ≤ᵇ (← DecodeM.dialect).cpu.avx10Version
  | .digit n => do return regOf (← DecodeM.modrm) == n
  | .has f => DecodeM.has f
  | .hasUnless512 f => do return (← DecodeM.lengthCode) == 2 || (← DecodeM.has f)
  | .intel => do return !(← DecodeM.amd)
  | .lengthIn lengths => do return (lengths.map Length.code).contains (← DecodeM.lengthCode)
  | .locked => do return (← DecodeM.head).lock
  | .mandatory p => do return (← DecodeM.head).mandatory == p
  | .memory => do return !(← DecodeM.isRegister)
  | .modrm byte => do return (← DecodeM.modrm).toNat == byte
  | .noRep => do return (← DecodeM.head).rep == .none
  | .noRex2 => do return !(← DecodeM.head).rex2
  | .not64 => do return !(← DecodeM.in64BitMode)
  | .only64 => DecodeM.in64BitMode
  | .register => DecodeM.isRegister
  | .rex2 => do return (← DecodeM.head).rex2
  | .rexB => do return (← DecodeM.head).b != 0
  | .size32 => do return !(← DecodeM.operand64)
  | .size64 => DecodeM.operand64
  | .w bit => bit.holds
  | .w0 => do return !(← DecodeM.head).w
  | .w1 => do return (← DecodeM.head).w
  | .wig => pure true
  | amd | intel
  | avx10Aux
  | avx10v2
  | digit (n : Nat)
  | has (f : Feature)
  | hasUnless512 (f : Feature)
  | lengthIn (lengths : List Length)
  | mandatory (p : MandatoryPrefix)
  | modrm (byte : Nat)
  | noRep
  | only64 | not64
  | register | memory
  | rexB | locked | rex2 | noRex2 | apx
  | size32 | size64
  | w (bit : WBit)
  | wig | w0 | w1
  ⟨first, count, [⟨.evex, .lengthIn [.v128] :: conditions, .unscaled⟩], read⟩
  ⟨first, count, [⟨.legacy, conditions, .unscaled⟩], read⟩
  ⟨first, count, encodings.flatMap fun e => e p, read⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Legacy opcodes -/
/-! An opcode map is a list of lines. A line names opcodes as the manuals write them (`0x0F38F9`),
/-! Common encodings. A number at the end of an EVEX name is the width of a lane. -/
/-! The older encodings of an integer instruction, by the extension that introduced it. -/
/-! Vector opcodes: one line for every encoding. -/
/-- A BF16 instruction of AVX10.2. It has no embedded rounding. -/
/-- A line that only some processors accept, or that the manuals leave open. -/
/-- A line that processors accept, though a manual reserves it. -/
/-- A VEX instruction that APX also encodes with EVEX. -/
/-- AVX at 128 bits, AVX2 at 256. -/
/-- Legacy instructions in EVEX map 4. APX 3.1.5. -/
/-- Needs AVX-512F as well. -/
/-- One encoding of a line. -/
/-- The `count` opcodes from `first`, their encodings and how their operands are read. -/
/-- The form in map 4 of a one-byte or 0F opcode. It takes no F2 or F3. -/
/-- The MMX form has no prefix, whatever the line says. -/
/-- The MMX forms that came with SSE need it or AMD's extensions to MMX. APM 5 PAVGB. -/
@[expose] public section
abbrev Encodings := MandatoryPrefix → List Variant
Comments give the mnemonics; PADDB also stands for VPADDB. -/
def bfloat16Op (p : MandatoryPrefix) (code : Nat) (read : DecodeM Instr) : Line :=
def evex (needs : List Feature) (bit : WBit) (t : TupleType) : Encodings :=
def evex128 : List Feature → WBit → TupleType → Encodings := evexAt [.v128]
def evex16 : Encodings := evex [.avx512fp16] .w0 (.full 2)
def evex256Up (needs : List Feature) (bit : WBit) (t : TupleType) : Encodings :=
def evex32 : Encodings := evex [] .w0 (.full 4)
def evex512 : List Feature → WBit → TupleType → Encodings := evexAt [.v512]
def evex64 : Encodings := evex [] .w1 (.full 8)
def evexAt (lengths : List Length) (needs : List Feature) : WBit → TupleType → Encodings :=
def evexBw : Encodings := evex [.avx512bw] .wig .fullMem
def evexScalar : List Feature → WBit → TupleType → Encodings := evexAt [.v128, .v256, .v512]
def evexScalar16 : Encodings := evexScalar [.avx512fp16] .w0 (.bytes 2)
def evexScalar32 : Encodings := evexScalar [] .w0 (.bytes 4)
def evexScalar64 : Encodings := evexScalar [] .w1 (.bytes 8)
def evexWhen (c : When) (bit : WBit) (t : TupleType) : Encodings :=
def given (conditions : List When) (l : Line) : Line :=
def lenient (d : Choice) (l : Line) : Line :=
def map4 (first count : Nat) (conditions : List When) (read : DecodeM Instr) : Line :=
def mmx (needs : List Feature) : Encodings := fun _ => sse needs .np
def mmxOfSse : Encodings := fun p => mmx [.sse] p ++ mmx [.mmxExt] p
def needing (c : When) (e : Encodings) : Encodings :=
def op (code : Nat) : List When → DecodeM Instr → Line := ops code 1
def ops (first count : Nat) (conditions : List When) (read : DecodeM Instr) : Line :=
def promoted (first count : Nat) (conditions : List When) : DecodeM Instr → Line :=
def reserved (d : Choice) (l : Line) : Line :=
def sinceMmx : Encodings := fun p => mmx [.mmx] p ++ sse [.sse2] p ++ vexInt .wig p
def sinceSse1 : Encodings := fun p => mmxOfSse p ++ sse [.sse2] p ++ vexInt .wig p
def sinceSse2 : Encodings := fun p => mmx [.mmx, .sse2] p ++ sse [.sse2] p ++ vexInt .wig p
def sinceSse41 : Encodings := fun p => sse [.sse41] p ++ vexInt .wig p
def sinceSsse3 : Encodings := fun p => mmx [.mmx, .ssse3] p ++ sse [.ssse3] p ++ vexInt .wig p
def sse (needs : List Feature) : Encodings := variant .legacy [.v128] needs .wig .unscaled
def variant (e : Encoding) (lengths : List Length) (needs : List Feature) (bit : WBit)
def vector (p : MandatoryPrefix) (code : Nat) : List Encodings → DecodeM Instr → Line :=
def vectors (p : MandatoryPrefix) (first count : Nat) (encodings : List Encodings)
def vex (needs : List Feature) (bit : WBit) : Encodings :=
def vex128 (needs : List Feature) (bit : WBit) : Encodings :=
def vex256 (needs : List Feature) (bit : WBit) : Encodings :=
def vexAvx : Encodings := vex [.avx] .wig
def vexAvx128 : Encodings := vex128 [.avx] .wig
def vexInt (bit : WBit) : Encodings := fun p => vex128 [.avx] bit p ++ vex256 [.avx2] bit p
def vexOrApx (needs : List Feature) (bit : WBit) : Encodings :=
def WBit.holds : WBit → DecodeM Bool
def When.holds : When → DecodeM Bool
def withVl : Encodings → Encodings := needing (.hasUnless512 .avx512vl)
end X86.Decode
inductive WBit
inductive When
module
namespace X86.Decode
open Insn
public import X86.Decode.DecodeM
public import X86.Syntax.Instr
structure Line where
structure Variant where
the conditions that select it, and how to read the instruction. The first line that fits is used.
