




















    broadcast := a.broadcast || b.broadcast, nd := a.nd || b.nd,
    lock := false, noTrack := false, zeroing := false, broadcast := false, nd := false,
    mask := a.mask.or b.mask, w := a.w || b.w, lock := a.lock || b.lock,
    noTrack := a.noTrack || b.noTrack, zeroing := a.zeroing || b.zeroing,
    recorded := a.recorded.or b.recorded, imm := a.imm ++ b.imm, needs := a.needs ++ b.needs }
    recorded := none, imm := [], needs := [] }
    rep := a.rep.or b.rep, low := a.low + b.low, reg := a.reg.or b.reg, vvvv := a.vvvv.or b.vvvv,
    rm := a.rm.or b.rm, length := a.length.or b.length, rounding := a.rounding.or b.rounding,
    vvvv := none, rm := none, length := none, rounding := none, mask := none, w := false,
  (reg vvvv : Option RegField)
  (w lock noTrack zeroing broadcast nd : Bool)
  /-- A number written as is, with no further rule. -/
  /-- Added to the opcode. -/
  /-- SPL, BPL, SIL and DIL need REX; AH, CH, DH and BH exclude it. -/
  /-- The bits of opcode and ModRM that an x87 instruction records. -/
  /-- The MMX form of an opcode that also has an SSE form. The MMX form has no prefix. -/
  /-- The operand cannot be written. -/
  /-- The size that prefix 66 selects. -/
  addressSize : Option Size16Up
  imm : List Byte
  length : Option Length
  low : Nat
  mask : Option (Bits 3)
  needs : List Need
  recorded : Option (Bits 11)
  rep : Option Rep
  rm : Option RmField
  rounding : Option Rounding
  seg : Option Seg
  size : Option Size16To32
  { size := a.size.or b.size, addressSize := a.addressSize.or b.addressSize, seg := a.seg.or b.seg,
  { size := none, addressSize := none, seg := none, rep := none, low := 0, reg := none,
  | .gpr n => n <ᵇ 16 || d.apx
  | .gpr n | .withRex n | .noRex n | .vec n | .plain n => n
  | .inOpcode r | .reg r => r
  | .inOpcode r | .reg r => r.number
  | .mem .. | .vsib .. => true
  | .mem origin _ _ => ((indexOf origin).map Gpr.number).getD 0
  | .mem origin _ _ => baseOf origin
  | .noRex _ => !h.rex
  | .plain _ => true
  | .reg (.vec n) => n % 16
  | .reg (.vec n) => n / 16 * 8
  | .reg _ => true
  | .vec n => n <ᵇ 16 || h.encoding == .evex
  | .vsib _ index _ _ => index % 16
  | .vsib _ index _ _ => some (.vec (index / 16 * 16))
  | .vsib base _ _ _ => base
  | .withRex _ => h.rex
  | .withRex _ => true
  | _ => .plain 0
  | _ => 0
  | _ => false
  | _ => false
  | _ => false
  | _ => none
  | _ => none
  | either (c d : When)
  | encoding (e : Encoding)
  | fails (c : When)
  | gpr (n : Nat)
  | holds (c : When)
  | impossible
  | inOpcode (r : RegField)
  | mem (origin : AddrOrigin) (disp : Bits 64) (sib : Bool)
  | mmx | notMmx
  | noRex (n : Nat)
  | noRounding | tracked
  | notEncoding (e : Encoding)
  | plain (n : Nat)
  | reg (r : RegField)
  | rm => (rm.base.map Gpr.number).getD 0
  | vec (n : Nat)
  | vsib (base : Option Gpr) (index : Nat) (scale : Scale) (disp : Bits 64)
  | withRex (n : Nat)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What operands put in the fields of an instruction. -/
/-- EVEX keeps the fifth bit of a VSIB index where it keeps that of `vvvv`. -/
/-- If both set an optional field, the first wins. -/
/-- The number whose upper bits are B3 and B4. -/
/-- The number whose upper bits are X3 and X4. X3 is the fifth bit of a vector register. -/
/-- What an operand asks of the rest of the instruction. -/
@[expose] public section
def blank : Operands :=
def join (parts : List Operands) : Operands := parts.foldr Operands.merge blank
def Operands.merge (a b : Operands) : Operands :=
def RegField.fits (d : Dialect) (h : Head) : RegField → Bool
def RegField.needsRex : RegField → Bool
def RegField.number : RegField → Nat
def RmField.base : RmField → Option Gpr
def RmField.baseNumber : RmField → Nat
def RmField.indexNumber : RmField → Nat
def RmField.isMemory : RmField → Bool
def RmField.isRegister : RmField → Bool
def RmField.register : RmField → RegField
def RmField.vectorIndex : RmField → Option RegField
end X86.Encode
inductive Need
inductive RegField
inductive RmField
module
namespace X86.Encode
open Insn Decode
public import X86.Decode.Line
public import X86.Encode.Address
structure Operands where
