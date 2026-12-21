-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Operands

/-! A form is one way to write an instruction: an opcode, one of its encodings, and operands. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

structure Form where
  opcode : Nat
  variant : Variant
  operands : Operands

/-! ## What the conditions of an opcode put in its fields -/

def prefixIn : List When → MandatoryPrefix
  | [] => .np
  | .mandatory p :: _ => p
  | _ :: rest => prefixIn rest

def setsW : When → Bool
  | .w .w1 | .w .size64 => true
  | _ => false

def regBits : When → Option RegField
  | .digit n => some (.plain n)
  | .modrm n => some (.plain (n / 8 % 8))
  | _ => none

def rmBits : When → Option RmField
  | .modrm n => some (.reg (.plain (n % 8)))
  | .register => some (.reg (.plain 0))
  | _ => none

def shortest : When → Option Length
  | .lengthIn lengths => lengths.head?
  | _ => none

def Form.opcodeKey (f : Form) : Nat := f.opcode + f.operands.low

def Form.reg (f : Form) : RegField :=
  (f.operands.reg.or (f.variant.conditions.findSome? regBits)).getD (.plain 0)

/-- With no r/m operand and none fixed by the opcode, there is no ModRM byte. -/
def Form.rm (f : Form) : RmField :=
  (f.operands.rm.or (f.variant.conditions.findSome? rmBits)).getD (.inOpcode (.plain 0))

def Form.vvvv (f : Form) : RegField := (f.operands.vvvv.or f.rm.vectorIndex).getD (.plain 0)

def Form.length (f : Form) : Length :=
  (f.operands.length.or (f.variant.conditions.findSome? shortest)).getD .v128

def Form.lengthBits (f : Form) : Bits 2 :=
  match f.operands.rounding with
  | some (.static mode) => mode.toBits
  | some _ => 0#2
  | none => Bits.ofNat 2 f.length.code

/-- The segment, unless it is the usual one. -/
def Form.segOverride (f : Form) : Option Seg :=
  f.operands.seg.filter (· != DecodeM.usualSeg f.rm.base)

/-- The map number of an opcode written as in the maps (`0x0F38F9`, `0x04F6`). -/
def mapOf (opcode : Nat) : Nat :=
  ([(0x0F, 1), (0x0F38, 2), (0x0F3A, 3)].lookup (opcode / 256)).getD (opcode / 256)

def upper (n : Nat) : Nat := 8 * bit3 n + 16 * bit4 n

/-- The prefixes and opcode. Upper bits of register numbers choose REX or REX2; in map 4 and under
VEX and EVEX, `pp` stands for 66, F3 or F2. -/
def Form.head (d : Dialect) (f : Form) : Head :=
  let o := f.operands
  let map := mapOf f.opcodeKey
  let legacy := f.variant.encoding == .legacy
  let p := prefixIn f.variant.conditions
  let otherSize := o.size.any fun s => (s == .b16) != (d.mode.codeSize == .b16)
  let pp := if legacy then .np else if otherSize then .p66 else p
  let w := o.w || f.variant.conditions.any setsW
  let top := max f.reg.number (max f.rm.baseNumber f.rm.indexNumber)
  let rex2 := legacy && (16 ≤ᵇ top || f.variant.conditions.contains .rex2)
  { lock := o.lock, prefix66 := (legacy || map == 4) && (otherSize || p == .p66),
    prefix67 := o.addressSize.any (· != d.mode.codeSize),
    prefix3E := o.noTrack || f.segOverride == some .ds,
    rep := if legacy then o.rep.getD p.rep else if map == 4 then pp.rep else .none,
    seg := if o.noTrack && (d.allSegments || !d.is64Bit) then some .ds else f.segOverride,
    encoding := f.variant.encoding,
    rex := map == 4 || rex2 ||
      (legacy && (w || 8 ≤ᵇ top || f.reg.needsRex || f.rm.register.needsRex)),
    rex2 := rex2, w := w, r := upper f.reg.number, x := 8 * bit3 f.rm.indexNumber,
    b := upper f.rm.baseNumber, x4 := 16 * bit4 f.rm.indexNumber, vvvv := f.vvvv.number % 16,
    v4 := 16 * bit4 f.vvvv.number, pp := pp, ll := f.lengthBits, aaa := o.mask.getD 0#3,
    z := o.zeroing, evexB := o.broadcast || o.rounding.isSome, nd := o.nd, map := map,
    opcode := byte f.opcodeKey, modrm := none }

/-- A recorded ModRM byte fixes the width of the displacement and whether SIB follows. -/
def Form.writing (least : Nat) (d : Dialect) (f : Form) (sib : Bool) : Writing :=
  { dispUnit := DecodeM.dispScale (f.head d) f.variant.tuple
    least := (f.operands.recorded.map (·.field 6 2)).getD least
    sib := sib || (f.operands.recorded.getD 0#11).field 0 3 == 4 }

def Form.operandBytes (least : Nat) (d : Dialect) (f : Form) : Option (List Byte) :=
  match f.rm with
  | .inOpcode _ => some []
  | .reg r => some (modrmBytes f.reg.number ⟨3, r.number % 8, []⟩)
