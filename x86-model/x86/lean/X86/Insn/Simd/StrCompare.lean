


















      cf := !hits.isEmpty, of := hits.contains 0, af := false, pf := false
      flags
      persistFlags)
      sf := left.length <ᵇ c.capacity, zf := right.length <ᵇ c.capacity }
    (right.drop i).take visible.length == visible
    c.aggregation.holds c.capacity left right i != c.polarity.negates right.length i
    let short ← showsIf .pcmpstrLengthNarrow (encoding == .vex)
    let visible := left.take (capacity - i)
    pure (.explicit (if short then .b32 else .b64))
    Sem (List (Bits c.width)) :=
    Sem Unit := do
    { f with
  (List.range c.capacity).filter fun i =>
  flags
  length.cut ((List.range c.capacity).map (x.lane c.width)) lengthReg
  let flags := setFlags fun f =>
  let hits := c.hits left right
  let left ← c.string length (← readVec 128 first) .rax
  let length ← c.length.under encoding
  let right ← c.string length (← readUnaligned 128 second) .rdx
  match c.output with
  second.flagsFirst flags
  setLanes 0#128 (lanes.map fun i => (i, Bits.allOnes w))
  sign.toInt range.1 ≤ᵇ sign.toInt x && sign.toInt x ≤ᵇ sign.toInt range.2
  writeOrRestart encoding (c.write encoding hits)
  | .bitMask => writeVec encoding xmm0 (onesAt 1 hits)
  | .charMask => writeVec encoding xmm0 (onesAt c.width hits)
  | .equalAny => right[i]?.any left.contains
  | .equalEach => left[i]? == right[i]?
  | .equalOrdered =>
  | .explicit .b64 => do
  | .explicit size => do return chars.take (Bits.toInt (← readGpr size.size lengthReg)).natAbs
  | .firstIndex => writeGpr .b32 .rcx (Bits.ofNat 32 (hits.headD c.capacity))
  | .implicit => pure (chars.takeWhile fun x => x != 0#w)
  | .lastIndex => writeGpr .b32 .rcx (Bits.ofNat 32 (hits.reverse.headD c.capacity))
  | .maskedNegative => i <ᵇ rightLength
  | .mem a => whenShown .pcmpstrFlagsBeforeFault (faultLate a 16 .read do
  | .negative => true
  | .positive => false
  | .ranges sign => right[i]?.any fun x => (inPairs left).any (sign.between x)
  | .reg _ => pure ()
  | _ => []
  | a :: b :: rest => (a, b) :: inPairs rest
  | length => pure length
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Comparison of two strings, each held in 128 bits. SDM 2B 4.1. -/
/-- An odd last element is dropped. -/
/-- The operand may fault after it was read, and what `flags` sets is then kept. -/
/-- The test at position `i`. Positions past both strings are equal, and a substring may run past
/-- VEX.W selects 64-bit lengths, except under `pcmpstrLengthNarrow`. -/
@[expose] public section
abbrev StrCompare.width (c : StrCompare) : Nat := c.char.size.bits
def Aggregation.holds (capacity : Nat) (left right : List (Bits w)) (i : Nat) : Aggregation → Bool
def inPairs : List α → List (α × α)
def onesAt (w : Nat) (lanes : List Nat) : Bits 128 :=
def Polarity.negates (rightLength i : Nat) : Polarity → Bool
def Sign.between (sign : Sign) (x : Bits w) (range : Bits w × Bits w) : Bool :=
def StrCompare.capacity (c : StrCompare) : Nat := 128 / c.width
def StrCompare.hits (c : StrCompare) (left right : List (Bits c.width)) : List Nat :=
def StrCompare.run (c : StrCompare) (encoding : Encoding) (first : VReg) (second : VecMem) :
def StrCompare.string (c : StrCompare) (length : StrLength) (x : Bits 128) (lengthReg : Gpr) :
def StrCompare.write (c : StrCompare) (encoding : Encoding) (hits : List Nat) : Sem Unit :=
def StrLength.cut (chars : List (Bits w)) (lengthReg : Gpr) : StrLength → Sem (List (Bits w))
def StrLength.under (encoding : Encoding) : StrLength → Sem StrLength
def VecMem.flagsFirst (flags : Sem Unit) : VecMem → Sem Unit
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Scalar
public import X86.Insn.Simd.VecOperand
public import X86.Syntax.Simd
the last position. -/
variable {w : Nat} {α : Type}
