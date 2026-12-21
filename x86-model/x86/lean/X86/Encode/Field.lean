-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Form
public import X86.Syntax.VecShape

/-! Writers for the operand types. Each undoes the reader of the same name in `Decode`. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {α β : Type} {sz : Size}

def needing (n : Need) : Operands := { blank with needs := [n] }
def impossible : Operands := needing .impossible
def require (ok : Bool) : Operands := if ok then blank else impossible

/-! ## Sizes -/

def opSize16or32 (s : Size16To32) : Operands := { blank with size := some s }

def opSize : Size16Up → Operands
  | .b16 => opSize16or32 .b16
  | .b32 => opSize16or32 .b32
  | .b64 => { needing (.holds .only64) with w := true }

def opSizeOrByte : Size → Operands
  | .b8 => blank
  | .b16 => { opSize .b16 with low := 1 }
  | .b32 => { opSize .b32 with low := 1 }
  | .b64 => { opSize .b64 with low := 1 }

def opSize32or64 : Size32Up → Operands
  | .b32 => needing (.holds (.w .size32))
  | .b64 => opSize .b64

def tableOpSize : Size16Up → Operands
  | .b64 => needing (.holds .only64)
  | s => { opSize s with needs := [.holds .not64] }

def stackOpSize : Size16Up → Operands
  | .b16 => opSize .b16
  | .b32 => { opSize .b32 with needs := [.holds .not64] }
  | .b64 => needing (.holds .only64)

def branchOpSize : Size16Up → Operands
  | .b16 => { opSize .b16 with needs := [.either .not64 .amd] }
  | s => stackOpSize s

def length (l : Length) : Operands := { blank with length := some l }
def vexLength (l : VexLength) : Operands := length l.length

/-! ## Addresses -/

def addressSize : Size16Up → Operands
  | .b16 => { needing (.holds .not64) with addressSize := some .b16 }
  | .b32 => { blank with addressSize := some .b32 }
  | .b64 => { needing (.holds .only64) with addressSize := some .b64 }

def dataSeg (s : Seg) : Operands := { blank with seg := some s }

def mem (a : Address) : Operands :=
  { addressSize a.addressSize with seg := some a.seg, rm := some (.mem a.origin a.disp false) }

def vsib (a : Vsib) : Operands :=
  { join [require (a.addressSize != .b16), addressSize a.addressSize] with
    seg := some a.seg, rm := some (.vsib a.base a.index.toNat a.scale a.disp) }

def signed {n : Nat} (bits : Nat) (v : Bits n) : Operands :=
  match signedBytes bits v with
  | some bytes => { blank with imm := bytes }
  | none => impossible

def moffs (a : Address) : Operands :=
  match a.origin with
  | .regs none none =>
    join [addressSize a.addressSize, dataSeg a.seg, signed a.addressSize.bits a.disp]
  | _ => impossible

/-- Operands for instructions that ignore them. -/
def anyRegister : Operands := { blank with rm := some (.reg (.plain 0)) }
def memoryAt (origin : AddrOrigin) : Operands := { blank with rm := some (.mem origin 0#64 false) }
def anyMemory : Operands := memoryAt (.regs (some .rbx) none)

/-! ## Integer operands -/

def inReg (r : RegField) : Operands := { blank with reg := some r }
def inRm (r : RegField) : Operands := { blank with rm := some (.reg r) }
def inVvvv (r : RegField) : Operands := { blank with vvvv := some r }
def inOpcode (r : RegField) : Operands :=
  { blank with rm := some (.inOpcode r), low := r.number % 8 }

def gpr (r : Gpr) : RegField := .gpr r.number

def highNumber : HighByte → Nat
  | .ah => 4
  | .ch => 5
  | .dh => 6
  | .bh => 7

def register : Reg sz → RegField
  | .high r => .noRex (highNumber r)
  | .low r =>
    if sz != .b8 then gpr r
    else if r.number / 4 == 1 then .withRex r.number else .plain r.number

def reg (r : Reg sz) : Operands := inReg (register r)
def regGpr (r : Gpr) : Operands := inReg (gpr r)
def vvvvGpr (r : Gpr) : Operands := inVvvv (gpr r)
def rmGpr (r : Gpr) : Operands := inRm (gpr r)
def opcodeGpr (r : Gpr) : Operands := inOpcode (gpr r)
def rmReg (r : Reg sz) : Operands := inRm (register r)
def opcodeReg (r : Reg sz) : Operands := inOpcode (register r)

def rm : RegMem sz → Operands
  | .reg r => rmReg r
  | .mem a => mem a

def rmSource : RegMemImm sz → Operands
  | .reg r => rmReg r
  | .mem a => mem a
  | .imm _ => impossible

def regMem16 : RegMem16 → Operands
  | .reg s r => join [opSize s, rmGpr r]
  | .mem a => mem a

/-- `anyRsp` is RSP with EVEX.X set, which are the bits of vector register 20. -/
def vectorGpr : GprMem → Operands
  | .reg r => rmGpr r
  | .mem _ => impossible
  | .anyRsp => { inRm (.vec 20) with needs := [.holds .amd] }

def gprMem : GprMem → Operands
  | .mem a => mem a
  | r => vectorGpr r

def unsigned {n : Nat} (v : Bits n) : Operands := { blank with imm := v.toBytes }

/-- The low bits of `v`, if the others are clear. -/
def narrowed {n : Nat} (bits : Nat) (v : Bits n) : Operands :=
  join [unsigned (v.zext bits), require ((v.zext bits).zext n == v)]

def imm8 (v : Byte) : Operands := unsigned v

def signedFor (sz : Size) (v : Bits 64) : Operands := signed (min sz.bits 32) v
def imm (sz : Size) (v : Bits sz.bits) : Operands := signed (min sz.bits 32) v
def signedImm8 (sz : Size) (v : Bits sz.bits) : Operands := signed 8 v

def regSource : RegImm sz → Operands
  | .reg r => reg r
  | .imm _ => impossible

def immSource (write : Bits sz.bits → Operands) : RegImm sz → Operands
  | .reg _ => impossible
  | .imm v => write v

def fullImm : RegImm sz → Operands := immSource (imm sz)
def byteImm : RegImm sz → Operands := immSource (signedImm8 sz)

def lock (l : Lock) : Operands := { blank with lock := l == .locked }

def rmwDest : RmwDest sz → Operands
  | .reg r => rmReg r
  | .mem l a => join [lock l, mem a]

def rmOperands (right : RegImm sz → Operands) : TwoOperands sz → Operands
  | .reg left (.reg r) => join [rmReg left, right (.reg r)]
  | .reg left (.imm v) => join [rmReg left, right (.imm v)]
  | .reg _ (.mem _) => impossible
  | .mem left r => join [mem left, right r]

def condCode : Cond → Nat
  | .overflow => 0
  | .noOverflow => 1
  | .below => 2
  | .aboveOrEqual => 3
  | .equal => 4
