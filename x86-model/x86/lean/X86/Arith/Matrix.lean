



















      ((List.range left.columns).map fun k => (left.element i k, right.element k j)))
    (format.toSingle (p.1.lane 16 i), format.toSingle (p.2.lane 16 i)))
    Bits 32 :=
    Bits 512 :=
    Ieee.mul Ieee.single (left.value (p.1.lane 8 i)) (right.value (p.2.lane 8 i))
    old.rowCount == left.rowCount && left.columns == right.rowCount.toNat
    product.accumulate c (old.element i j)
    terms.foldl (fun sum p => sum + Bits.ofInt 32 (dotProduct 8 left right p.1 p.2)) old
    TileProduct → Bits 32
  (Ieee.binary Ieee.single Mxcsr.flushing (Ieee.add .nearest) x y).value
  Bits.ofList 512 ((List.range columns).map fun j => conversion.apply (t.element i j))
  Bits.ofList 512 ((List.range old.columns).map fun j =>
  let columns := if i <ᵇ t.rowCount.toNat then t.columns else 0
  let products := terms.flatMap fun p => (List.range 4).map fun i =>
  let sum := fun i => sumProducts (terms.map fun p =>
  let sum := products.foldl (fun sum x => Ieee.add .nearest sum.whole x.whole) (.ratio false 0 1)
  old.usable && left.usable && right.usable && old.rowBytes == right.rowBytes &&
  roundSingle (Ieee.add .nearest old (unpackSingle (roundSingle sum)))
  terms.foldl (fun sum p => Ieee.flushedMulAdd p.1 p.2 sum) 0#32
  tileAdd old (tileAdd (sum 0) (sum 1))
  unpackSingle (Format16.toSingle (format.toHalf x) .half)
  | .fp8 left right => float8Products left right (Ieee.unpack Ieee.single c old) terms
  | .infinite s | .dividedByZero s => .infinity s
  | .int8 left right =>
  | .invalid => .nan false
  | .ratio s a b => .finite s (a / b)
  | .tcmmimfp16ps => pairProducts .half old (terms.map fun p => (swapParts p.1, p.2))
  | .tcmmrlfp16ps => pairProducts .half old (terms.map fun p => (conjugate p.1, p.2))
  | .tcvtrowd2ps => (Ieee.ofInt Ieee.single Mxcsr.initial x.toInt).value
  | .tcvtrowps2 format half => setLanes 0#32 [(half.index, format.ofSingle x)]
  | .tdpbf16ps => pairProducts .bfloat16 old terms
  | .tdpfp16ps => pairProducts .half old terms
  | .tilemovrow => x
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Products of tiles, and conversions of their rows. -/
/-- Exact on sums of FP8 products, which are whole numbers of units. -/
/-- One element of the result, from a row of the left factor zipped with a column of the right. -/
/-- The even and the odd halves of the elements are summed separately. -/
/-- The exact sum of the products is rounded and then added. Any NaN gives the default NaN. -/
/-- The sum of the products, rounded after each one. -/
/-- Zero outside the configured shape. -/
@[expose] public section
def conjugate (x : Bits 32) : Bits 32 := x.setBit 31 (!x.msb)
def ExactResult.whole : ExactResult → FloatValue
def float8Products (left right : Format8) (old : FloatValue) (terms : List (Bits 32 × Bits 32)) :
def Format8.value (format : Format8) (x : Bits 8) : FloatValue :=
def multipliable (old left right : Tile) : Bool :=
def pairProducts (format : Format16) (old : Bits 32) (terms : List (Bits 32 × Bits 32)) : Bits 32 :=
def roundSingle (e : ExactResult) : Bits 32 := (Ieee.finish Ieee.single Mxcsr.flushing [] e).value
def RowConversion.apply (x : Bits 32) : RowConversion → Bits 32
def RowConversion.row (conversion : RowConversion) (t : Tile) (i : Nat) : Bits 512 :=
def sumProducts (terms : List (Bits 32 × Bits 32)) : Bits 32 :=
def swapParts (x : Bits 32) : Bits 32 := x.lane 16 0 ++ x.lane 16 1
def tileAdd (x y : Bits 32) : Bits 32 :=
def TileProduct.accumulate (c : Mxcsr) (old : Bits 32) (terms : List (Bits 32 × Bits 32)) :
def TileProduct.row (product : TileProduct) (c : Mxcsr) (old left right : Tile) (i : Nat) :
def unpackSingle : Bits 32 → FloatValue := Ieee.unpack Ieee.single Mxcsr.flushing
end Insn
end X86
module
namespace Insn
namespace X86
public import X86.Arith.Convert
public import X86.Arith.Fp8
public import X86.Syntax.VecShape
