-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Quirk
public import X86.Syntax.Operand
public import X86.Decode.Parser
public import X86.State.Mode

/-! Prefixes and the opcode byte. SDM 2A 2.1 to 2.3 and 2.7, APM 3 ch. 1, APX 3.1.2. -/

@[expose] public section
namespace X86.Decode
open Insn
open Parser (byte require)

/-- What the meaning of bytes depends on. -/
structure Dialect where
  cpu : CpuModel
  mode : Mode
  /-- CR4 and XCR0 enable APX. APX 3.1.4.2.1. -/
  apxEnabled : Bool
  /-- 64-bit code obeys every segment prefix. -/
  allSegments : Bool

def Dialect.is64Bit (d : Dialect) : Bool := d.mode.is64Bit

def Dialect.apx (d : Dialect) : Bool := d.apxEnabled && d.is64Bit && d.cpu.has .apx

/-- A prefix that selects among the instructions of an opcode. -/
inductive MandatoryPrefix | np | p66 | pF3 | pF2
  deriving DecidableEq

def MandatoryPrefix.ofBits (x : Bits 2) : MandatoryPrefix := [np, p66, pF3].getD x.toNat pF2

structure Head where
  (lock prefix66 prefix67 prefix3E : Bool)
  rep : Rep
  seg : Option Seg
  encoding : Encoding
  /-- REX, or a prefix of APX that stands in for it. -/
  rex : Bool
  (rex2 w : Bool)
  /-- Parts of register numbers, each already in its place. -/
  (r x b x4 vvvv v4 : Nat)
  /-- The prefix that VEX or EVEX stands in for. -/
  pp : MandatoryPrefix
  ll : Bits 2
  aaa : Bits 3
  z : Bool
  /-- Broadcast from memory, or rounding control on registers. -/
  evexB : Bool
  nd : Bool
  /-- Maps 1 to 3 are the escapes 0F, 0F 38 and 0F 3A. -/
  map : Nat
  opcode : Byte
  /-- The ModRM byte, once read. -/
  modrm : Option Byte

def Head.empty : Head :=
  { lock := false, prefix66 := false, prefix67 := false, prefix3E := false, rep := .none,
    seg := none, encoding := .legacy, rex := false, rex2 := false, w := false, r := 0, x := 0,
    b := 0, x4 := 0, vvvv := 0, v4 := 0, pp := .np, ll := 0#2, aaa := 0#3,
    z := false, evexB := false, nd := false, map := 0, opcode := 0#8, modrm := none }

/-! ## The three fields of a ModRM byte -/

abbrev modOf (m : Byte) : Nat := m.field 6 2
abbrev regOf (m : Byte) : Nat := m.field 3 3
abbrev rmOf (m : Byte) : Nat := m.field 0 3

/-! ## Prefixes -/

/-- The opcode with its escape bytes, or its map number: `0x0F38F9`, `0x05AE`. -/
def Head.opcodeKey (h : Head) : Nat :=
  256 * [0, 0x0F, 0x0F38, 0x0F3A].getD h.map h.map + h.opcode.toNat

def Head.mandatory (h : Head) : MandatoryPrefix :=
  match h.rep with
  | .rep => .pF3
  | .repne => .pF2
  | .none => if h.prefix66 then .p66 else h.pp

def Head.withRex (h : Head) (c : Byte) : Head :=
  { h with rex := c.bit 6, w := c.bit 3, r := 8 * c.field 2 1, x := 8 * c.field 1 1,
           b := 8 * c.field 0 1 }

/-- A REX prefix counts only directly before the opcode, so any other prefix clears it. -/
def Head.withPrefix (d : Dialect) (h : Head) (c : Byte) : Option Head :=
  let plain := h.withRex 0#8
  let legacySeg := fun (s : Seg) =>
    if d.is64Bit && !d.allSegments then plain else { plain with seg := some s }
  if d.is64Bit && c.field 4 4 == 4 then some (h.withRex c)
  else List.lookup c
    [(0xF0#8, { plain with lock := true }),
     (0xF2#8, { plain with rep := .repne }), (0xF3#8, { plain with rep := .rep }),
     (0x66#8, { plain with prefix66 := true }), (0x67#8, { plain with prefix67 := true }),
     (0x64#8, { plain with seg := some .fs }), (0x65#8, { plain with seg := some .gs }),
     (0x26#8, legacySeg .es), (0x2E#8, legacySeg .cs),
     (0x36#8, legacySeg .ss), (0x3E#8, { legacySeg .ds with prefix3E := true })]

/-- After REX2 the byte 0F and six rows of 16 opcodes are reserved, except for JMPABS. -/
def Head.allowsRex2 (h : Head) : Bool :=
