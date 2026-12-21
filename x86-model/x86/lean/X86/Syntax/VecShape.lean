-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Simd

/-! The common form of vector operands. A vector is a row of lanes; an EVEX mask register selects
the active lanes. -/

@[expose] public section
namespace X86.Insn

abbrev Length.bits : Length → Nat
  | .v128 => 128
  | .v256 => 256
  | .v512 => 512

def VexLength.length : VexLength → Length
  | .v128 => .v128
  | .v256 => .v256

def Half.index : Half → Nat
  | .low => 0
  | .high => 1

def xmm0 : VReg := 0#5

def Writemask.reg : Writemask → KReg
  | .k1 => ⟨1#3⟩
  | .k2 => ⟨2#3⟩
  | .k3 => ⟨3#3⟩
  | .k4 => ⟨4#3⟩
  | .k5 => ⟨5#3⟩
  | .k6 => ⟨6#3⟩
  | .k7 => ⟨7#3⟩

/-- What every vector operation needs to know about its operands. -/
structure Shape where
  encoding : Encoding
  length : Length
  lane : Size
  masking : Masking

abbrev Shape.bits (s : Shape) : Nat := s.length.bits

def Shape.bytes (s : Shape) : Nat := s.bits / 8

def Shape.lanes (s : Shape) : List Nat := List.range (s.bits / s.lane.bits)

/-- A shape without a mask. -/
abbrev Shape.whole (encoding : Encoding) (length : Length) (lane : Size) : Shape :=
  ⟨encoding, length, lane, .none⟩

def VecForm.shape {Mask : Type} (masking : Mask → Masking) (lane : Size) : VecForm Mask → Shape
  | .legacy => .whole .legacy .v128 lane
  | .vex length => .whole .vex length.length lane
  | .evex length mask => ⟨.evex, length, lane, masking mask⟩

def merging (k : Option Writemask) : Masking := (k.map .merge).getD .none

def VecMem.source : VecMem → VecSource
  | .reg v => .reg v
  | .mem a => .mem a

def FloatSource.source : FloatSource → VecSource
  | .reg _ v => .reg v
  | .mem a => .mem a
  | .broadcast a => .broadcast a

def FloatScalar.source : FloatScalar → VecSource
  | .reg _ v => .reg v
  | .mem a => .mem a

def VecSource.names (v : VReg) : VecSource → Bool
  | .reg u => u == v
  | _ => false

/-- The common form of `Unary`, `Packed`, `Unmasked` and `Scalar`. -/
structure Operands where
  shape : Shape
  (dst left : VReg)
  right : VecSource

variable {Last Mask Source : Type}

def Unary.operands (source : Last → VecSource) (lane : Size) : Unary Last → Operands
  | .legacy dst src => ⟨.whole .legacy .v128 lane, dst, dst, src.source⟩
  | .vex length dst src => ⟨.whole .vex length.length lane, dst, dst, src.source⟩
  | .evex length masking dst src => ⟨⟨.evex, length, lane, masking⟩, dst, dst, source src⟩

def Packed.operands (source : Last → VecSource) (lane : Size) : Packed Last → Operands
  | .legacy dst right => ⟨.whole .legacy .v128 lane, dst, dst, right.source⟩
  | .vex length dst left right => ⟨.whole .vex length.length lane, dst, left, right.source⟩
  | .evex length masking dst left right => ⟨⟨.evex, length, lane, masking⟩, dst, left, source right⟩

def Unmasked.operands : Unmasked → Operands
  | .legacy dst right => ⟨.whole .legacy .v128 .b64, dst, dst, right.source⟩
  | .vex length dst left right => ⟨.whole .vex length.length .b64, dst, left, right.source⟩
  | .evex length dst left right => ⟨.whole .evex length .b64, dst, left, right.source⟩

def Scalar.operands (source : Last → VecSource) (lane : Size) : Scalar Last → Operands
  | .legacy dst right => ⟨.whole .legacy .v128 lane, dst, dst, right.source⟩
  | .vex dst left right => ⟨.whole .vex .v128 lane, dst, left, right.source⟩
  | .evex masking dst left right => ⟨⟨.evex, .v128, lane, masking⟩, dst, left, source right⟩

def ScalarSource.shape (lane : Size) : ScalarSource → Shape
  | .legacy _ => .whole .legacy .v128 lane
  | .vex _ => .whole .vex .v128 lane
  | .evex _ => .whole .evex .v128 lane

def ScalarSource.source : ScalarSource → VecSource
  | .legacy src | .vex src => src.source
  | .evex src => src.source
