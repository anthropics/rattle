


































                ll := (p.slice 2 1).zext 2, pp := MandatoryPrefix.ofBits (p.slice 0 2),
                opcode := ← byte }
           b := 8 * c.field 0 1 }
           b := if d.is64Bit then 8 * inverted p 5 1 else 0,
           evexB := false }
           w := q.bit 7, vvvv := inverted q 3 4, pp := MandatoryPrefix.ofBits (q.slice 0 2) }
     (0x26#8, legacySeg .es), (0x2E#8, legacySeg .cs),
     (0x36#8, legacySeg .ss), (0x3E#8, { legacySeg .ds with prefix3E := true })]
     (0x64#8, { plain with seg := some .fs }), (0x65#8, { plain with seg := some .gs }),
     (0x66#8, { plain with prefix66 := true }), (0x67#8, { plain with prefix67 := true }),
     (0xF2#8, { plain with rep := .repne }), (0xF3#8, { plain with rep := .rep }),
    [(0xF0#8, { plain with lock := true }),
    b := 0, x4 := 0, vvvv := 0, v4 := 0, pp := .np, ll := 0#2, aaa := 0#3,
    encoding := .evex, map := p.field 0 3,
    encoding := .vex, map := p.field 0 5, ll := (q.slice 2 1).zext 2, opcode := ← byte }
    evexB := z.bit 4, aaa := z.slice 0 3, opcode := ← byte }
    if d.is64Bit && !d.allSegments then plain else { plain with seg := some s }
    let c ← byte
    let v ← h.vexOrEvex d c p
    match h.withPrefix d c with
    pure v
    r := if d.is64Bit then base.r + 16 * inverted p 4 1 else 0,
    require (v.opcodeKey == 0x0FAE && v.pp == .p66)
    rex := true, rex2 := true, map := p.field 7 1, r := low.r + 16 * p.field 6 1,
    seg := none, encoding := .legacy, rex := false, rex2 := false, w := false, r := 0, x := 0,
    v4 := 16 * inverted z 3 1, z := z.bit 7, ll := z.slice 5 2,
    x4 := 16 * inverted q 2 1, b := base.b + 16 * p.field 3 1,
    x4 := 16 * p.field 5 1, b := low.b + 16 * p.field 4 1, opcode := ← byte }
    z := false, evexB := false, nd := false, map := 0, opcode := 0#8, modrm := none }
    | none => h.opcodeFrom d c
    | some h' => parse d left h'
  (lock prefix66 prefix67 prefix3E : Bool)
  (r x b x4 vvvv v4 : Nat)
  (rex2 w : Bool)
  /-- 64-bit code obeys every segment prefix. -/
  /-- Broadcast from memory, or rounding control on registers. -/
  /-- CR4 and XCR0 enable APX. APX 3.1.4.2.1. -/
  /-- Maps 1 to 3 are the escapes 0F, 0F 38 and 0F 3A. -/
  /-- Parts of register numbers, each already in its place. -/
  /-- REX, or a prefix of APX that stands in for it. -/
  /-- The ModRM byte, once read. -/
  /-- The prefix that VEX or EVEX stands in for. -/
  256 * [0, 0x0F, 0x0F38, 0x0F3A].getD h.map h.map + h.opcode.toNat
  aaa : Bits 3
  allSegments : Bool
  apxEnabled : Bool
  cpu : CpuModel
  deriving DecidableEq
  else if c == 0x0F#8 then h.escape
  else if c == 0x3A#8 then do pure { h with map := 3, opcode := ← byte }
  else if c == 0xD5#8 && d.apx then h.rex2From
  else if modOf p == 3 then .mayReject .clwbUnderVex do
  else List.lookup c
  else pure { h with map := 1, opcode := c }
  else pure { h with opcode := c }
  else pure { h with opcode := c, modrm := some p }
  encoding : Encoding
  evexB : Bool
  h.opcodeKey == 0xA1 || (h.opcode != 0x0F#8 && !reservedRows.contains (h.opcodeKey / 16))
  if c == 0x38#8 then do pure { h with map := 2, opcode := ← byte }
  if c == 0xC4#8 || c == 0xC5#8 || c == 0x62#8 then h.vector d c
  if c == 0xC5#8 then h.vex2 p else if c == 0xC4#8 then h.vex3 d p else h.evex d p
  if cpu.hidesFma4 && c == 0xC4#8 && p.field 0 5 == 3 then .unmodelled else .invalid
  if d.is64Bit && c.field 4 4 == 4 then some (h.withRex c)
  if d.is64Bit || (d.mode.hasVex && modOf p == 3) then h.vexOrEvex d c p
  if h.rex || h.prefix66 || h.lock || h.rep != .none then rejectPrefix d.cpu c p else pure ()
  let base := h.withPayload d p q
  let c ← byte
  let full := { base with
  let full := { low with
  let legacySeg := fun (s : Seg) =>
  let low := h.withRex p
  let p ← byte
  let p ← byte
  let plain := h.withRex 0#8
  let q ← byte
  let q ← byte
  let reservedRows := [0x4, 0x7, 0xA, 0xE, 0x0F3, 0x0F8]
  let z ← byte
  ll : Bits 2
  map : Nat
  match h.rep with
  mode : Mode
  modrm : Option Byte
  nd : Bool
  opcode : Byte
  pp : MandatoryPrefix
  pure (if full.map == 4 then full.asLegacy else full)
  pure full
  pure { h with encoding := .vex, map := 1, r := 8 * inverted p 7 1, vvvv := inverted p 3 4,
  pure { h.withPayload d p q with
  rep : Rep
  require (!h.rex)
  require (d.apx || (d.cpu.has .avx512f && vectorMaps.contains (p.field 0 4)))
  require (d.apx || q.bit 2)
  require (vectorMaps.contains (p.field 0 5))
  require full.allowsRex2
  rex : Bool
  seg : Option Seg
  z : Bool
  { h with r := 8 * inverted p 7 1, x := 8 * inverted p 6 1,
  { h with rex := c.bit 6, w := c.bit 3, r := 8 * c.field 2 1, x := 8 * c.field 1 1,
  { h with rex := true, prefix66 := h.pp == .p66, rep := h.pp.rep, nd := h.evexB,
  { lock := false, prefix66 := false, prefix67 := false, prefix3E := false, rep := .none,
  | .none => if h.prefix66 then .p66 else h.pp
  | .np | .p66 => .none
  | .pF2 => .repne
  | .pF3 => .rep
  | .rep => .pF3
  | .repne => .pF2
  | .succ left, h => do
  | .zero, _ => .tooLong
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Prefixes -/
/-! ## The three fields of a ModRM byte -/
/-! Prefixes and the opcode byte. SDM 2A 2.1 to 2.3 and 2.7, APM 3 ch. 1, APX 3.1.2. -/
/-- A prefix that selects among the instructions of an opcode. -/
/-- A REX prefix counts only directly before the opcode, so any other prefix clears it. -/
/-- After REX2 the byte 0F and six rows of 16 opcodes are reserved, except for JMPABS. -/
/-- C4, C5 and 62 start VEX or EVEX. Outside 64-bit mode they are LES, LDS and BOUND, unless the
/-- Map 4 holds legacy instructions, for which EVEX stands in for REX and the other prefixes. -/
/-- Processors that hide FMA4 run some instructions of VEX map 3 despite an invalid prefix. -/
/-- The fields three-byte VEX and EVEX share. -/
/-- The maps that VEX, or EVEX without APX, may name. -/
/-- The most bytes an instruction may have. -/
/-- The opcode with its escape bytes, or its map number: `0x0F38F9`, `0x05AE`. -/
/-- What the meaning of bytes depends on. -/
@[expose] public section
abbrev modOf (m : Byte) : Nat := m.field 6 2
abbrev regOf (m : Byte) : Nat := m.field 3 3
abbrev rmOf (m : Byte) : Nat := m.field 0 3
def Dialect.apx (d : Dialect) : Bool := d.apxEnabled && d.is64Bit && d.cpu.has .apx
def Dialect.is64Bit (d : Dialect) : Bool := d.mode.is64Bit
def Head.allowsRex2 (h : Head) : Bool :=
def Head.asLegacy (h : Head) : Head :=
def Head.empty : Head :=
def Head.escape (h : Head) : Parser Head := do
def Head.evex (d : Dialect) (h : Head) (p : Byte) : Parser Head := do
def Head.mandatory (h : Head) : MandatoryPrefix :=
def Head.opcodeFrom (d : Dialect) (h : Head) (c : Byte) : Parser Head :=
def Head.opcodeKey (h : Head) : Nat :=
def Head.parse (d : Dialect) : (left : Nat) → Head → Parser Head
def Head.rex2From (h : Head) : Parser Head := do
def Head.vector (d : Dialect) (h : Head) (c : Byte) : Parser Head := do
def Head.vex2 (h : Head) (p : Byte) : Parser Head := do
def Head.vex3 (d : Dialect) (h : Head) (p : Byte) : Parser Head := do
def Head.vexOrEvex (d : Dialect) (h : Head) (c p : Byte) : Parser Head := do
def Head.withPayload (d : Dialect) (h : Head) (p q : Byte) : Head :=
def Head.withPrefix (d : Dialect) (h : Head) (c : Byte) : Option Head :=
def Head.withRex (h : Head) (c : Byte) : Head :=
def inverted (c : Byte) (lo len : Nat) : Nat := Bits.field (~~~c) lo len
def MandatoryPrefix.ofBits (x : Bits 2) : MandatoryPrefix := [np, p66, pF3].getD x.toNat pF2
def MandatoryPrefix.rep : MandatoryPrefix → Rep
def maxLength : Nat := 15
def rejectPrefix (cpu : CpuModel) (c p : Byte) : Parser Unit :=
def vectorMaps : List Nat := [1, 2, 3, 5, 6, 7]
end X86.Decode
inductive MandatoryPrefix | np | p66 | pF3 | pF2
module
namespace X86.Decode
next byte starts with 11. In a mode without VEX, only CLWB may then run. -/
open Insn
open Parser (byte require)
public import X86.Config.Quirk
public import X86.Decode.Parser
public import X86.State.Mode
public import X86.Syntax.Operand
structure Dialect where
structure Head where
