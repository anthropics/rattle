








































      (legacy && (w || 8 ≤ᵇ top || f.reg.needsRex || f.rm.register.needsRex)),
      disp origin).map (modrmBytes f.reg.number)
    (addressBytes d.is64Bit (f.operands.addressSize.getD d.mode.codeSize) (f.writing least d sib)
    (encodings : List Encodings) (parts : List Operands) : List Form :=
    (withSib (f.writing least d true) scale index disp base).map (modrmBytes f.reg.number)
    [f.reg, f.rm.register, f.vvvv].all (·.fits d h) && f.rm.vectorIndex.all (·.fits d h) &&
    b := upper f.rm.baseNumber, x4 := 16 * bit4 f.rm.indexNumber, vvvv := f.vvvv.number % 16,
    else none
    encoding := f.variant.encoding,
    f.operands.seg.all fun s => h.seg.all (· == s) && f.segOverride.all (· == .ds)
    f.segmentFits h && f.broadcastFits && f.roundingFits
    if f.valid d && f.operands.recorded.all (· == recorded) && all.length ≤ᵇ maxLength then some all
    least := (f.operands.recorded.map (·.field 6 2)).getD least
    let all := headBytes (f.head d) ++ operands ++ f.operands.imm
    let recorded := (f.head d).opcode.zext 3 ++ operands.headD 0#8
    opcode := byte f.opcodeKey, modrm := none }
    prefix3E := o.noTrack || f.segOverride == some .ds,
    prefix67 := o.addressSize.any (· != d.mode.codeSize),
    rep := if legacy then o.rep.getD p.rep else if map == 4 then pp.rep else .none,
    rex := map == 4 || rex2 ||
    rex2 := rex2, w := w, r := upper f.reg.number, x := 8 * bit3 f.rm.indexNumber,
    seg := if o.noTrack && (d.allSegments || !d.is64Bit) then some .ds else f.segOverride,
    sib := sib || (f.operands.recorded.getD 0#11).field 0 3 == 4 }
    v4 := 16 * bit4 f.vvvv.number, pp := pp, ll := f.lengthBits, aaa := o.mask.getD 0#3,
    z := o.zeroing, evexB := o.broadcast || o.rounding.isSome, nd := o.nd, map := map,
    ⟨code, { v with conditions := conditions ++ v.conditions }, join parts⟩
  !f.operands.broadcast || (f.rm.isMemory && (DecodeM.broadcastBytes f.variant.tuple).isSome)
  !f.operands.noTrack ||
  ([(0x0F, 1), (0x0F38, 2), (0x0F3A, 3)].lookup (opcode / 256)).getD (opcode / 256)
  (encodings.flatMap fun e => e p).map fun (v : Variant) =>
  (f.operandBytes least d).bind fun operands =>
  (f.operands.length.or (f.variant.conditions.findSome? shortest)).getD .v128
  (f.operands.reg.or (f.variant.conditions.findSome? regBits)).getD (.plain 0)
  (f.operands.rm.or (f.variant.conditions.findSome? rmBits)).getD (.inOpcode (.plain 0))
  [⟨code, ⟨.evex, .lengthIn [.v128] :: conditions, .unscaled⟩, join parts⟩]
  [⟨code, ⟨.legacy, conditions, .unscaled⟩, join parts⟩]
  f.operands.rounding.isNone || (f.rm.isRegister && f.operands.length.all (· == .v512))
  f.operands.seg.filter (· != DecodeM.usualSeg f.rm.base)
  headValid d h && f.variant.conditions.all (f.meets d) && f.operands.needs.all (f.grants d) &&
  let h := f.head d
  let legacy := f.variant.encoding == .legacy
  let map := mapOf f.opcodeKey
  let o := f.operands
  let otherSize := o.size.any fun s => (s == .b16) != (d.mode.codeSize == .b16)
  let p := prefixIn f.variant.conditions
  let pp := if legacy then .np else if otherSize then .p66 else p
  let rex2 := legacy && (16 ≤ᵇ top || f.variant.conditions.contains .rex2)
  let top := max f.reg.number (max f.rm.baseNumber f.rm.indexNumber)
  let w := o.w || f.variant.conditions.any setsW
  map4 code (.noRep :: .has .apxNciNddNf :: conditions)
  match f.operands.rounding with
  match f.rm with
  op code conditions parts ++ map4 moved conditions parts
  opcode : Nat
  operands : Operands
  variant : Variant
  { dispUnit := DecodeM.dispScale (f.head d) f.variant.tuple
  { lock := o.lock, prefix66 := (legacy || map == 4) && (otherSize || p == .p66),
  | .amd => d.cpu.hasQuirk .amdEncodings
  | .apx => d.apx
  | .avx10Aux => 2 ≤ᵇ d.cpu.avx10Version || (d.cpu.has .avx10 && d.cpu.has .avx10Aux)
  | .avx10v2 => 2 ≤ᵇ d.cpu.avx10Version
  | .digit n => f.reg.number % 8 == n
  | .digit n => some (.plain n)
  | .either c e => f.meets d c || f.meets d e
  | .encoding e => f.variant.encoding == e
  | .fails c => !f.meets d c
  | .has feature => d.cpu.has feature
  | .hasUnless512 feature => f.shownLength == .v512 || d.cpu.has feature
  | .holds c => f.meets d c
  | .impossible => false
  | .inOpcode _ => some []
  | .intel => !d.cpu.hasQuirk .amdEncodings
  | .lengthIn lengths => lengths.contains f.shownLength
  | .lengthIn lengths => lengths.head?
  | .locked => f.operands.lock
  | .mandatory p :: _ => p
  | .mandatory p => (f.head d).mandatory == p
  | .mem origin disp sib =>
  | .memory => f.rm.isMemory
  | .mmx => isMmx (f.head d)
  | .modrm n => !f.rm.isMemory && 0xC0 + 8 * (f.reg.number % 8) + f.rm.register.number % 8 == n
  | .modrm n => some (.plain (n / 8 % 8))
  | .modrm n => some (.reg (.plain (n % 8)))
  | .noRep => (f.head d).rep == .none
  | .noRex2 => !(f.head d).rex2
  | .noRounding => f.operands.rounding.isNone
  | .not64 => !d.is64Bit
  | .notEncoding e => f.variant.encoding != e
  | .notMmx => !isMmx (f.head d)
  | .only64 => d.is64Bit
  | .reg r => some (modrmBytes f.reg.number ⟨3, r.number % 8, []⟩)
  | .register => !f.rm.isMemory
  | .register => some (.reg (.plain 0))
  | .rex2 => (f.head d).rex2
  | .rexB => (f.head d).b != 0
  | .size32 => !(d.is64Bit && w)
  | .size64 => d.is64Bit && w
  | .tracked => !(f.head d).prefix3E
  | .vsib base index scale disp =>
  | .w .w1 | .w .size64 => true
  | .w bit => wAllows d (f.head d).w bit
  | .w0 => !w
  | .w1 => w
  | .wig => true
  | [] => .np
  | _ :: rest => prefixIn rest
  | _ => false
  | _ => none
  | _ => none
  | _ => none
  | none => Bits.ofNat 2 f.length.code
  | some (.static mode) => mode.toBits
  | some _ => 0#2
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## What the conditions of an opcode put in its fields -/
/-! A form is one way to write an instruction: an opcode, one of its encodings, and operands. -/
/-! The ways to state an opcode, as in the decoder's maps. Operands come in the order of reading. -/
/-- `least` is the narrowest displacement allowed: none if possible (0), at least one byte (1) or
/-- A legacy opcode and its twin in map 4, with the same conditions. -/
/-- A recorded ModRM byte fixes the width of the displacement and whether SIB follows. -/
/-- NOTRACK shares prefix 3E with DS, so it must leave the segment as it is. -/
/-- Only a memory operand of a kind that has lanes can be broadcast. -/
/-- Rounding control needs a register operand and, if there is a length, 512 bits. -/
/-- The dialect can encode these fields, and every condition and need of the form holds. -/
/-- The map number of an opcode written as in the maps (`0x0F38F9`, `0x04F6`). -/
/-- The prefixes and opcode. Upper bits of register numbers choose REX or REX2; in map 4 and under
/-- The segment, unless it is the usual one. -/
/-- With no r/m operand and none fixed by the opcode, there is no ModRM byte. -/
/-- With rounding control, EVEX.L'L holds the rounding mode and the length reads as 512 bits. -/
@[expose] public section
def Form.broadcastFits (f : Form) : Bool :=
def Form.bytes (least : Nat) (d : Dialect) (f : Form) : Option (List Byte) :=
def Form.grants (d : Dialect) (f : Form) : Need → Bool
def Form.head (d : Dialect) (f : Form) : Head :=
def Form.length (f : Form) : Length :=
def Form.lengthBits (f : Form) : Bits 2 :=
def Form.meets (d : Dialect) (f : Form) : When → Bool
def Form.opcodeKey (f : Form) : Nat := f.opcode + f.operands.low
def Form.operandBytes (least : Nat) (d : Dialect) (f : Form) : Option (List Byte) :=
def Form.reg (f : Form) : RegField :=
def Form.rm (f : Form) : RmField :=
def Form.roundingFits (f : Form) : Bool :=
def Form.segmentFits (h : Head) (f : Form) : Bool :=
def Form.segOverride (f : Form) : Option Seg :=
def Form.shownLength (f : Form) : Length := if f.operands.rounding.isSome then .v512 else f.length
def Form.valid (d : Dialect) (f : Form) : Bool :=
def Form.vvvv (f : Form) : RegField := (f.operands.vvvv.or f.rm.vectorIndex).getD (.plain 0)
def Form.writing (least : Nat) (d : Dialect) (f : Form) (sib : Bool) : Writing :=
def isMmx (h : Head) : Bool := h.encoding == .legacy && h.mandatory == .np
def map4 (code : Nat) (conditions : List When) (parts : List Operands) : List Form :=
def mapOf (opcode : Nat) : Nat :=
def onlyIf (b : Bool) (forms : List Form) : List Form := if b then forms else []
def op (code : Nat) (conditions : List When) (parts : List Operands) : List Form :=
def prefixIn : List When → MandatoryPrefix
def promoted (code : Nat) (conditions : List When) : List Operands → List Form :=
def regBits : When → Option RegField
def rmBits : When → Option RmField
def setsW : When → Bool
def shortest : When → Option Length
def upper (n : Nat) : Nat := 8 * bit3 n + 16 * bit4 n
def vector : MandatoryPrefix → Nat → List Encodings → List Operands → List Form := vectorIf []
def vectorIf (conditions : List When) (p : MandatoryPrefix) (code : Nat)
def wAllows (d : Dialect) (w : Bool) : WBit → Bool
def withApx (code moved : Nat) (conditions : List When) (parts : List Operands) : List Form :=
end X86.Encode
full width (2). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.Operands
structure Form where
VEX and EVEX, `pp` stands for 66, F3 or F2. -/
