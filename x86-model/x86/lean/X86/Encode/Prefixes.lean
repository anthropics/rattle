-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Head

/-! Writing prefixes and the opcode. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def byte (n : Nat) : Byte := Bits.ofNat 8 n
def flag (b : Bool) : Nat := if b then 1 else 0
def bit3 (n : Nat) : Nat := n / 8 % 2
def bit4 (n : Nat) : Nat := n / 16 % 2
def byteIf (b : Bool) (c : Byte) : List Byte := if b then [c] else []

def segPrefix : Seg → Byte
  | .es => 0x26#8
  | .cs => 0x2E#8
  | .ss => 0x36#8
  | .ds => 0x3E#8
  | .fs => 0x64#8
  | .gs => 0x65#8

def ppBits : MandatoryPrefix → Nat
  | .np => 0
  | .p66 => 1
  | .pF3 => 2
  | .pF2 => 3

def addressPrefixes (h : Head) : List Byte :=
  (if h.prefix3E then [0x3E#8] else (h.seg.map segPrefix).toList) ++ byteIf h.prefix67 0x67#8

def legacyPrefixes (h : Head) : List Byte :=
  byteIf h.lock 0xF0#8 ++ byteIf h.prefix66 0x66#8 ++ byteIf (h.rep == .rep) 0xF3#8 ++
    byteIf (h.rep == .repne) 0xF2#8

def wrxb (h : Head) : Nat := 8 * flag h.w + 4 * bit3 h.r + 2 * bit3 h.x + bit3 h.b

def legacyEscape (h : Head) : List Byte :=
  if h.rex2 then
    [0xD5#8, byte (128 * h.map + 64 * bit4 h.r + 32 * bit4 h.x4 + 16 * bit4 h.b + wrxb h)]
  else byteIf h.rex (byte (0x40 + wrxb h)) ++
    [[], [0x0F#8], [0x0F#8, 0x38#8]].getD h.map [0x0F#8, 0x3A#8]

