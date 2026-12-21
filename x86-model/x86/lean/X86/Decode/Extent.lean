-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.DecodeM

/-! How many bytes a processor fetches before it finds that the bytes are invalid. The length
follows from the mode, the vendor, the prefixes, the opcode, ModRM and SIB. -/

@[expose] public section
namespace X86.Decode
open Insn
namespace Extent
open DecodeM

def among (c : Nat) (ranges : List (Nat × Nat)) : Bool := ranges.any fun r => r.1 ≤ᵇ c && c ≤ᵇ r.2

def skip (n : Nat) : DecodeM Unit := parse ((Parser.bytes n).bind fun _ => .ret ())

/-- A constant has at most four bytes. -/
def skipConstant (size : Size16Up) : DecodeM Unit := skip (min 4 (size.bits / 8))

/-- F6 and F7 are TEST, B8 to BF load a full-width constant, A0 to A3 take an address, E8 and E9
an offset, and 9A and EA a far pointer. -/
def oneByteConstant (c : Nat) : DecodeM Unit := do
  let tests ← if among c [(0xF6, 0xF7)] then do pure ((← modrm).field 4 2 == 0) else pure false
  let accumulator := c <ᵇ 0x40 && among (c % 8) [(4, 5)]
  let sized := tests || accumulator || among c [(0x80, 0x81), (0xA8, 0xA9), (0xC6, 0xC7)]
  let oneMore := among c [(0x6A, 0x6B), (0x70, 0x7F), (0x82, 0x83), (0xB0, 0xB7), (0xC0, 0xC1),
    (0xCD, 0xCD), (0xD4, 0xD5), (0xE0, 0xE7), (0xEB, 0xEB)]
  if oneMore || (sized && c % 2 == 0) then skip 1
  else if sized || among c [(0x68, 0x69)] then do skipConstant (← opSize)
  else if among c [(0xB8, 0xBF)] then do skip ((← opSize).size.bits / 8)
  else if among c [(0xA0, 0xA3)] then do skip ((← addressSize).size.bits / 8)
  else if among c [(0xE8, 0xE9)] then do skipConstant (← branchOpSize)
  else if c == 0x9A || c == 0xEA then do
    skipConstant (← opSize)
    skip 2
  else skip (([(0xC2, 2), (0xC8, 3), (0xCA, 2)].lookup c).getD 0)

/-- What follows 8F and the byte that names the map. Zen counts a constant only in map 10. -/
def xop : DecodeM Unit := do
  let map := (← modrm).field 0 5
  changeHead fun h => { h with modrm := none }
  skip 2
  skipOperand
  skip (if map == 10 then 4 else 0)

def oneByte (c : Nat) : DecodeM Unit := do
  let operand := (c <ᵇ 0x40 && c % 8 <ᵇ 4) || among c [(0x62, 0x63), (0x69, 0x69), (0x6B, 0x6B),
    (0x80, 0x8F), (0xC0, 0xC1), (0xC4, 0xC7), (0xD0, 0xD3), (0xD8, 0xDF), (0xF6, 0xF7),
    (0xFE, 0xFF)]
  let isXop ← if c == 0x8F then do pure (regOf (← modrm) != 0) else pure false
  if isXop && (← amd) && !(← head).rex then xop else if operand then skipOperand else pure ()
  oneByteConstant c

def branchOffset : DecodeM Unit := do
  if (← head).encoding == .legacy then do skipConstant (← branchOpSize)
  else do skip (if (← dialect).mode.codeSize == .b16 && !(← amd) then 2 else 4)

/-- 20 to 23 move control and debug registers, 70 to 73 shuffle and shift, and 80 to 8F branch. -/
def twoByte (c : Nat) : DecodeM Unit := do
  let sse4a := (← amd) && (← head).encoding != .evex
  let unused := if ← amd then [0xA6, 0xA7, 0xB9, 0xFF].contains c else c == 0x0F
  let bare := among c [(0x04, 0x0C), (0x0E, 0x0E), (0x24, 0x27), (0x30, 0x3F), (0x77, 0x77),
