






















































  (dst left : VReg)
  encoding : Encoding
  lane : Size
  length : Length
  masking : Masking
  right : VecSource
  shape : Shape
  | .broadcast a => .broadcast a
  | .evex _ => .evex
  | .evex _ => .whole .evex .v128 lane
  | .evex _ _ => .evex
  | .evex _ _ _ _ => .evex
  | .evex _ _ _ _ => .evex
  | .evex _ _ _ _ => .evex
  | .evex _ _ _ _ => .evex
  | .evex _ _ _ _ _ => .evex
  | .evex _ _ _ _ right => right.rounding
  | .evex _ _ _ right => right.rounding
  | .evex _ _ _ src => rounding src
  | .evex length dst left right => ⟨.whole .evex length .b64, dst, left, right.source⟩
  | .evex length mask => ⟨.evex, length, lane, masking mask⟩
  | .evex length masking dst left right => ⟨⟨.evex, length, lane, masking⟩, dst, left, source right⟩
  | .evex length masking dst src => .vec (.evex length masking dst src)
  | .evex length masking dst src => ⟨⟨.evex, length, lane, masking⟩, dst, dst, source src⟩
  | .evex mask => ⟨.evex, .v128, lane, masking mask⟩
  | .evex mask _ _ _ => .evex mask
  | .evex masking dst left right => ⟨⟨.evex, .v128, lane, masking⟩, dst, left, source right⟩
  | .evex src => src.rounding
  | .evex src => src.source
  | .high => 1
  | .k1 => ⟨1#3⟩
  | .k2 => ⟨2#3⟩
  | .k3 => ⟨3#3⟩
  | .k4 => ⟨4#3⟩
  | .k5 => ⟨5#3⟩
  | .k6 => ⟨6#3⟩
  | .k7 => ⟨7#3⟩
  | .legacy => .legacy
  | .legacy => .whole .legacy .v128 lane
  | .legacy => .whole .legacy .v128 lane
  | .legacy _ => .legacy
  | .legacy _ => .whole .legacy .v128 lane
  | .legacy _ _ => .legacy
  | .legacy _ _ => .legacy
  | .legacy _ _ => .legacy
  | .legacy _ _ => .legacy
  | .legacy _ _ => .legacy
  | .legacy _ _ => .legacy
  | .legacy _ _ => xmm0
  | .legacy _ src | .vex _ _ src | .evex _ _ _ src => src
  | .legacy dst => .vec (.legacy dst (.reg dst))
  | .legacy dst _ | .vex dst _ _ | .evex _ dst _ _ => dst
  | .legacy dst right => .legacy dst right
  | .legacy dst right => ⟨.whole .legacy .v128 .b64, dst, dst, right.source⟩
  | .legacy dst right => ⟨.whole .legacy .v128 lane, dst, dst, right.source⟩
  | .legacy dst right => ⟨.whole .legacy .v128 lane, dst, dst, right.source⟩
  | .legacy dst src => ⟨.whole .legacy .v128 lane, dst, dst, src.source⟩
  | .legacy left _ | .vex _ left _ | .evex _ _ left _ => left
  | .legacy src | .vex src => src.source
  | .low => 0
  | .mem _ => .mxcsr
  | .mem a => .mem a
  | .mem a => .mem a
  | .mem a => .mem a
  | .mem form _ _ => form.encoding
  | .mem form _ _ => form.shape merging lane
  | .mmx dst => .mmx dst (.reg dst)
  | .reg _ _ src | .mem _ _ src => src
  | .reg _ v => .reg v
  | .reg _ v => .reg v
  | .reg form _ _ => form.encoding
  | .reg form _ _ => form.shape id lane
  | .reg rounding _ => rounding
  | .reg rounding _ => rounding
  | .reg u => u == v
  | .reg v => .reg v
  | .v128 => .v128
  | .v128 => 128
  | .v256 => .v256
  | .v256 => 256
  | .v512 => 512
  | .vex => .whole .vex .v128 lane
  | .vex _ => .vex
  | .vex _ => .vex
  | .vex _ => .whole .vex .v128 lane
  | .vex _ _ _ => .vex
  | .vex _ _ _ => .vex
  | .vex _ _ _ => .vex
  | .vex _ _ _ => .vex
  | .vex _ _ _ _ => .vex
  | .vex _ _ _ _ => .vex
  | .vex _ _ _ _ selector => selector
  | .vex dst left right => ⟨.whole .vex .v128 lane, dst, left, right.source⟩
  | .vex length => .whole .vex length.length lane
  | .vex length dst left right => ⟨.whole .vex length.length .b64, dst, left, right.source⟩
  | .vex length dst left right => ⟨.whole .vex length.length lane, dst, left, right.source⟩
  | .vex length dst left right _ => .vex length dst left right
  | .vex length dst src => .vec (.vex length dst (.reg src))
  | .vex length dst src => ⟨.whole .vex length.length lane, dst, dst, src.source⟩
  | _ => .mxcsr
  | _ => .mxcsr
  | _ => .mxcsr
  | _ => .mxcsr
  | _ => .mxcsr
  | _ => false
  ⟨.evex, t.length, lane, merging t.mask⟩
  ⟨encoding, length, lane, .none⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Encodings -/
/-! Only the last source of an EVEX form sets rounding. -/
/-! The common form of vector operands. A vector is a row of lanes; an EVEX mask register selects
/-- A shape without a mask. -/
/-- The common form of `Unary`, `Packed`, `Unmasked` and `Scalar`. -/
/-- The register whose other lanes are kept: in the legacy form, the destination. -/
/-- What every vector operation needs to know about its operands. -/
@[expose] public section
abbrev Length.bits : Length → Nat
abbrev Shape.bits (s : Shape) : Nat := s.length.bits
abbrev Shape.whole (encoding : Encoding) (length : Length) (lane : Size) : Shape :=
def FloatScalar.rounding : FloatScalar → Rounding
def FloatScalar.source : FloatScalar → VecSource
def FloatSource.rounding : FloatSource → Rounding
def FloatSource.source : FloatSource → VecSource
def Half.index : Half → Nat
def MaskOperands.shape (lane : Size) (t : MaskOperands Last) : Shape :=
def Merged.dst : Merged Mask Source → VReg
def Merged.encoding : Merged Mask Last → Encoding
def Merged.form : Merged Mask Source → ScalarForm Mask
def Merged.left : Merged Mask Source → VReg
def Merged.src : Merged Mask Source → Source
def merging (k : Option Writemask) : Masking := (k.map .merge).getD .none
def Packed.encoding : Packed Last → Encoding
def Packed.operands (source : Last → VecSource) (lane : Size) : Packed Last → Operands
def Packed.rounding : Packed FloatSource → Rounding
def Scalar.encoding : Scalar Last → Encoding
def Scalar.operands (source : Last → VecSource) (lane : Size) : Scalar Last → Operands
def Scalar.rounding : Scalar FloatScalar → Rounding
def ScalarForm.shape (masking : Mask → Masking) (lane : Size) : ScalarForm Mask → Shape
def ScalarSource.encoding : ScalarSource → Encoding
def ScalarSource.rounding : ScalarSource → Rounding
def ScalarSource.shape (lane : Size) : ScalarSource → Shape
def ScalarSource.source : ScalarSource → VecSource
def Shape.bytes (s : Shape) : Nat := s.bits / 8
def Shape.lanes (s : Shape) : List Nat := List.range (s.bits / s.lane.bits)
def Shifted.embed : Shifted → OrMmx (Unary VecSource)
def SignBlend.selector : SignBlend → VReg
def SignBlend.sources : SignBlend → Unmasked
def Unary.encoding : Unary Last → Encoding
def Unary.operands (source : Last → VecSource) (lane : Size) : Unary Last → Operands
def Unary.rounding (rounding : Last → Rounding) : Unary Last → Rounding
def Unmasked.encoding : Unmasked → Encoding
def Unmasked.operands : Unmasked → Operands
def VecDest.encoding : VecDest → Encoding
def VecDest.shape (lane : Size) : VecDest → Shape
def VecDest.src : VecDest → VReg
def VecForm.encoding : VecForm Mask → Encoding
def VecForm.shape {Mask : Type} (masking : Mask → Masking) (lane : Size) : VecForm Mask → Shape
def VecMem.source : VecMem → VecSource
def VecSource.names (v : VReg) : VecSource → Bool
def VexLength.length : VexLength → Length
def Writemask.reg : Writemask → KReg
def xmm0 : VReg := 0#5
end X86.Insn
module
namespace X86.Insn
public import X86.Syntax.Simd
structure Operands where
structure Shape where
the active lanes. -/
variable {Last Mask Source : Type}
