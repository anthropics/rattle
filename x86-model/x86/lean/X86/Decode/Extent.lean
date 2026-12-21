



















      changeHead fun _ => h
      else if c == 0x0F#8 then escaped else oneByte c.toNat
      if [0x62, 0xC4, 0xC5].contains c.toNat then escapedVector asBound c.toNat
      prefixed asBound left
    (0x80, 0x8F), (0xC0, 0xC1), (0xC4, 0xC7), (0xD0, 0xD3), (0xD8, 0xDF), (0xF6, 0xF7),
    (0xA0, 0xA2), (0xA8, 0xAA), (0xC8, 0xCF)]
    (0xCD, 0xCD), (0xD4, 0xD5), (0xE0, 0xE7), (0xEB, 0xEB)]
    (0xFE, 0xFF)]
    changeHead fun h => { h with encoding := if c == 0x62 then .evex else .vex, modrm := none }
    fun _ => .ret ()).upTo maxLength
    inMap map
    let c ← parse Parser.byte
    match Head.withPrefix (← dialect) (← head) c with
    skip (([(0xC4, 1), (0x62, 2)].lookup c).getD 0)
    skip (if sse4a && c == 0x78 then 2 else if oneMore then 1 else 0)
    skip (map - 2)
    skip 2
    skipConstant (← opSize)
    skipOperand
    skipOperand
    | none =>
    | some h => do
  ((Extent.prefixed asBound maxLength ⟨d, .empty, .unscaled, none, []⟩).bind
  changeHead fun h => { h with modrm := none }
  else do
  else do skip (if (← dialect).mode.codeSize == .b16 && !(← amd) then 2 else 4)
  else if among c [(0x20, 0x23)] then skip 1
  else if among c [(0x80, 0x8F)] then branchOffset
  else if among c [(0xA0, 0xA3)] then do skip ((← addressSize).size.bits / 8)
  else if among c [(0xB8, 0xBF)] then do skip ((← opSize).size.bits / 8)
  else if among c [(0xE8, 0xE9)] then do skipConstant (← branchOpSize)
  else if c == 0x62 && !(← has .avx512f) then unmodelled else do
  else if c == 0x9A || c == 0xEA then do
  else if sized || among c [(0x68, 0x69)] then do skipConstant (← opSize)
  else skip (([(0xC2, 2), (0xC8, 3), (0xCA, 2)].lookup c).getD 0)
  if (← head).encoding == .legacy then do skipConstant (← branchOpSize)
  if bare || unused || (sse4a && among c [(0x7A, 0x7B)]) then pure ()
  if isXop && (← amd) && !(← head).rex then xop else if operand then skipOperand else pure ()
  if map == 0 || (c == 0x62 && asBound) then oneByte c
  if map == 1 then twoByte c.toNat else do
  if oneMore || (sized && c % 2 == 0) then skip 1
  if third then inMap (2 + c.field 1 1) else twoByte c.toNat
  let accumulator := c <ᵇ 0x40 && among (c % 8) [(4, 5)]
  let bare := among c [(0x04, 0x0C), (0x0E, 0x0E), (0x24, 0x27), (0x30, 0x3F), (0x77, 0x77),
  let c ← parse Parser.byte
  let c ← parse Parser.byte
  let isXop ← if c == 0x8F then do pure (regOf (← modrm) != 0) else pure false
  let legacy := (!(← in64BitMode) && modOf p != 3) || ((← amd) && (← head).rex)
  let map := (← modrm).field 0 5
  let map ← vectorMap c (← modrm)
  let named := if c == 0xC5 then 1 else p.field 0 2
  let oneMore := among c [(0x6A, 0x6B), (0x70, 0x7F), (0x82, 0x83), (0xB0, 0xB7), (0xC0, 0xC1),
  let oneMore := among c [(0x70, 0x73), (0xC4, 0xC6)] || [0x0F, 0xA4, 0xAC, 0xBA, 0xC2].contains c
  let operand := (c <ᵇ 0x40 && c % 8 <ᵇ 4) || among c [(0x62, 0x63), (0x69, 0x69), (0x6B, 0x6B),
  let sized := tests || accumulator || among c [(0x80, 0x81), (0xA8, 0xA9), (0xC6, 0xC7)]
  let sse4a := (← amd) && (← head).encoding != .evex
  let tests ← if among c [(0xF6, 0xF7)] then do pure ((← modrm).field 4 2 == 0) else pure false
  let third := c == 0x38#8 || c == 0x3A#8 || (c.field 3 5 == 7 && !(← amd))
  let unknown := (← amd) && (named == 0 || (c == 0xC4 && p.field 2 3 != 0))
  let unused := if ← amd then [0xA6, 0xA7, 0xB9, 0xFF].contains c else c == 0x0F
  oneByteConstant c
  pure (if legacy then 0 else if unknown then 2 else named)
  skip (if map == 10 then 4 else 0)
  skip 2
  skipOperand
  | .next k, b => k b
  | .succ left => do
  | .zero => parse .tooLong
  | p, _ => p
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How many bytes a processor fetches before it finds that the bytes are invalid. The length
/-- 20 to 23 move control and debug registers, 70 to 73 shuffle and shift, and 80 to 8F branch. -/
/-- A constant has at most four bytes. -/
/-- EVEX without AVX-512 is covered only with `asBound`, which reads 62 as BOUND. -/
/-- F6 and F7 are TEST, B8 to BF load a full-width constant, A0 to A3 take an address, E8 and E9
/-- Give the parser a byte, if it wants one. -/
/-- Reads exactly the bytes of one instruction, valid or not. It gives `unmodelled` for EVEX without
/-- The map after C4, C5 or 62 and the byte `p`, or 0 if they are read as LES, LDS or BOUND.
/-- The opcode of map 1, 2 or 3 and what follows it. -/
/-- What follows 8F and the byte that names the map. Zen counts a constant only in map 10. -/
@[expose] public section
AMD reads an unknown map like map 2. The bytes of VEX and EVEX count also in the 8086 modes,
an offset, and 9A and EA a far pointer. -/
AVX-512 unless `asBound`. -/
def among (c : Nat) (ranges : List (Nat × Nat)) : Bool := ranges.any fun r => r.1 ≤ᵇ c && c ≤ᵇ r.2
def branchOffset : DecodeM Unit := do
def escaped : DecodeM Unit := do
def escapedVector (asBound : Bool) (c : Nat) : DecodeM Unit := do
def inMap (map : Nat) : DecodeM Unit := do
def invalidLength (d : Dialect) (asBound : Bool) : Parser Unit :=
def oneByte (c : Nat) : DecodeM Unit := do
def oneByteConstant (c : Nat) : DecodeM Unit := do
def Parser.step : Parser Unit → Byte → Parser Unit
def prefixed (asBound : Bool) : (left : Nat) → DecodeM Unit
def skip (n : Nat) : DecodeM Unit := parse ((Parser.bytes n).bind fun _ => .ret ())
def skipConstant (size : Size16Up) : DecodeM Unit := skip (min 4 (size.bits / 8))
def twoByte (c : Nat) : DecodeM Unit := do
def vectorMap (c : Nat) (p : Byte) : DecodeM Nat := do
def xop : DecodeM Unit := do
end Extent
end X86.Decode
follows from the mode, the vendor, the prefixes, the opcode, ModRM and SIB. -/
module
namespace Extent
namespace X86.Decode
open DecodeM
open Insn
public import X86.Decode.DecodeM
where `Head.vector` rejects them. -/
