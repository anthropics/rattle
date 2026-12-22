



















      (!h.rex2 || (d.apx && h.map <ᵇ 2 && h.allowsRex2))
      (d.apx || (d.cpu.has .avx512f && h.map != 4 && h.b <ᵇ 16 && h.x4 == 0))
      h.r <ᵇ 16 && h.b <ᵇ 16 && h.x4 == 0
     h.aaa.toNat)]
    [0xC5#8, vvvvByte h (1 - bit3 h.r) h.ll.toNat]
    [0xD5#8, byte (128 * h.map + 64 * bit4 h.r + 32 * bit4 h.x4 + 16 * bit4 h.b + wrxb h)]
    [[], [0x0F#8], [0x0F#8, 0x38#8]].getD h.map [0x0F#8, 0x3A#8]
    byteIf (h.rep == .repne) 0xF2#8
    d.mode.hasVex && !h.lock && !(if h.map == 4 then h.evexB else h.nd) &&
    else h.r + h.x + h.b + h.v4 == 0 && h.vvvv <ᵇ 8
    if d.is64Bit then d.allSegments || h.seg == none || h.seg == some .fs || h.seg == some .gs
    noEvexFields h && d.mode.hasVex && !h.lock && h.ll.toNat <ᵇ 2 &&
    noEvexFields h && h.vvvv == 0 && h.ll == 0#2 && (!h.rex || d.is64Bit) &&
   byte (128 * flag h.z + 32 * h.ll.toNat + 16 * flag (h.evexB || h.nd) + 8 * (1 - bit4 h.v4) +
   vvvvByte h (flag h.w) (1 - bit4 h.x4),
  (if h.prefix3E then [0x3E#8] else (h.seg.map segPrefix).toList) ++ byteIf h.prefix67 0x67#8
  [0x62#8, byte (notRxb h + 16 * (1 - bit4 h.r) + 8 * bit4 h.b + h.map),
  byte (128 * top + 8 * (15 - h.vvvv) + 4 * middle + ppBits h.pp)
  byteIf h.lock 0xF0#8 ++ byteIf h.prefix66 0x66#8 ++ byteIf (h.rep == .rep) 0xF3#8 ++
  else [0xC4#8, byte (notRxb h + h.map), vvvvByte h (flag h.w) h.ll.toNat]
  else byteIf h.rex (byte (0x40 + wrxb h)) ++
  escapeValid d h &&
  if h.map == 1 && !h.w && h.x == 0 && h.b == 0 then
  if h.rex2 then
  match h.encoding with
  match h.encoding with
  | .cs => 0x2E#8
  | .ds => 0x3E#8
  | .es => 0x26#8
  | .evex =>
  | .evex => evexEscape h
  | .fs => 0x64#8
  | .gs => 0x65#8
  | .legacy =>
  | .legacy => legacyPrefixes h ++ legacyEscape h
  | .np => 0
  | .p66 => 1
  | .pF2 => 3
  | .pF3 => 2
  | .ss => 0x36#8
  | .vex =>
  | .vex => vexEscape h
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Writing prefixes and the opcode. -/
/-- The byte with vvvv. VEX and EVEX differ in bits 7 and 2. -/
/-- The dialect has every prefix that the head needs. -/
/-- The inverted R, X and B that start three-byte VEX and EVEX. -/
@[expose] public section
def addressPrefixes (h : Head) : List Byte :=
def bit3 (n : Nat) : Nat := n / 8 % 2
def bit4 (n : Nat) : Nat := n / 16 % 2
def byte (n : Nat) : Byte := Bits.ofNat 8 n
def byteIf (b : Bool) (c : Byte) : List Byte := if b then [c] else []
def escape (h : Head) : List Byte :=
def escapeValid (d : Dialect) (h : Head) : Bool :=
def evexEscape (h : Head) : List Byte :=
def flag (b : Bool) : Nat := if b then 1 else 0
def headBytes (h : Head) : List Byte := addressPrefixes h ++ escape h ++ [h.opcode]
def headValid (d : Dialect) (h : Head) : Bool :=
def legacyEscape (h : Head) : List Byte :=
def legacyPrefixes (h : Head) : List Byte :=
def noEvexFields (h : Head) : Bool := h.v4 == 0 && h.aaa == 0#3 && !h.z && !h.evexB && !h.nd
def notRxb (h : Head) : Nat := 128 * (1 - bit3 h.r) + 64 * (1 - bit3 h.x) + 32 * (1 - bit3 h.b)
def ppBits : MandatoryPrefix → Nat
def segPrefix : Seg → Byte
def vexEscape (h : Head) : List Byte :=
def vvvvByte (h : Head) (top middle : Nat) : Byte :=
def wrxb (h : Head) : Nat := 8 * flag h.w + 4 * bit3 h.r + 2 * bit3 h.x + bit3 h.b
end X86.Encode
module
namespace X86.Encode
open Insn Decode
public import X86.Decode.Head
