-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.DecodeM
public import X86.Syntax.General

/-! Readers for the operand types. `reg` and `rm` are the two fields of the ModRM byte, and `vvvv`
is the register named in a VEX or EVEX prefix. -/

@[expose] public section
namespace X86.Decode
open Insn
namespace Field
open DecodeM
variable {α β : Type} {sz : Size}

/-! ## Register numbers -/

def regNumber : DecodeM Nat := do return regOf (← modrm) + (← head).r
def rmNumber : DecodeM Nat := do return rmOf (← modrm) + (← head).b
def opcodeNumber : DecodeM Nat := do return (← head).opcode.field 0 3 + (← head).b

def reachable (n : Nat) : DecodeM Nat := do return if ← in64BitMode then n else n % 8

def vvvvNumber : DecodeM Nat := do
  consume .vvvv
  consume .v4
  reachable ((← head).vvvv + (← head).v4)

def registerOnly (number : DecodeM Nat) : DecodeM Nat := do
  require (← isRegister)
  number

/-! ## Integer operands -/

def opSize16or32 : DecodeM Size16To32 := do return if (← opSize) == .b16 then .b16 else .b32

def gpr (number : DecodeM Nat) : DecodeM Gpr := do
  let n ← number
  require (n <ᵇ 16 || (← dialect).apx)
  pure (.ofNumber n)

/-- Byte registers 4 to 7 without REX are the high bytes. -/
def register : (sz : Size) → DecodeM Nat → DecodeM (Reg sz)
  | .b8, number => do
    let n ← number
    let highBytes := [(4, HighByte.ah), (5, .ch), (6, .dh), (7, .bh)]
    let high := if (← head).rex then none else List.lookup n highBytes
    pure ((high.map .high).getD (.low (.ofNumber n)))
  | _, number => do return .low (← gpr number)

def reg : DecodeM (Reg sz) := register sz regNumber
def regGpr : DecodeM Gpr := gpr regNumber
def rmGpr : DecodeM Gpr := gpr rmNumber
def opcodeGpr : DecodeM Gpr := gpr opcodeNumber
def vvvvGpr : DecodeM Gpr := gpr vvvvNumber
def rmReg : DecodeM (Reg sz) := register sz (registerOnly rmNumber)
def opcodeReg : DecodeM (Reg sz) := register sz opcodeNumber

def rm : DecodeM (RegMem sz) := regOrMem (do return .reg (← rmReg)) .mem
def rmSource : DecodeM (RegMemImm sz) := regOrMem (do return .reg (← rmReg)) .mem

def regMem16 : DecodeM RegMem16 := regOrMem (do return .reg (← opSize) (← rmGpr)) .mem

/-- With EVEX.X set, AMD may misread RSP. AMD erratum 1513. -/
def vectorGpr : DecodeM GprMem := do
  let g ← gpr (registerOnly rmNumber)
  let h ← head
  pure (if g == .rsp && h.encoding == .evex && h.x != 0 && (← amd) then .anyRsp else .reg g)

def gprMem : DecodeM GprMem := regOrMem vectorGpr .mem

def unsigned (n : Nat) : DecodeM (Bits n) := do return Bits.zext n (← parse (Parser.unsigned n))
def imm8 : DecodeM (Bits 8) := unsigned 8

/-- An immediate byte whose bits from `used` up are reserved. -/
def controlByte (d : Choice) (used : Nat) : DecodeM Byte := do
  let b ← imm8
  reservedIf d (b >>> used != 0#8)
  pure b

/-- At most four bytes, sign-extended. -/
def signedFor (sz : Size) : DecodeM (Bits 64) := parse (Parser.signed (min sz.bits 32))

def imm (sz : Size) : DecodeM (Bits sz.bits) := do return Bits.zext sz.bits (← signedFor sz)
def signedImm8 (sz : Size) : DecodeM (Bits sz.bits) := do return Bits.zext sz.bits (← signedFor .b8)

def regSource : DecodeM (RegImm sz) := do return .reg (← reg)
def immSource (v : DecodeM (Bits sz.bits)) : DecodeM (RegImm sz) := do return .imm (← v)

def fullImm : DecodeM (RegImm sz) := immSource (imm sz)

/-- One byte, sign-extended. -/
def byteImm : DecodeM (RegImm sz) := immSource (signedImm8 sz)

def asSource : RegImm sz → RegMemImm sz
  | .reg r => .reg r
  | .imm v => .imm v

def lock : DecodeM Lock := do
  consume .lock
  pure (if (← head).lock then .locked else .unlocked)

def rmwDest : DecodeM (RmwDest sz) := do
  if ← isRegister then do pure (.reg (← rmReg)) else do pure (.mem (← lock) (← mem))

def rmOperands (right : DecodeM (RegImm sz)) : DecodeM (TwoOperands sz) := do
  if ← isRegister then do pure (.reg (← rmReg) (asSource (← right)))
  else do pure (.mem (← mem) (← right))

def inPlace : TwoOperands sz → DecodeM (RmwOperands sz)
  | .reg dst src => pure (.reg dst src)
  | .mem dst src => do return .mem (← lock) dst src

def rmwOperands (right : DecodeM (RegImm sz)) : DecodeM (RmwOperands sz) := do
  inPlace (← rmOperands right)

/-- The operand bytes are read and dropped. -/
def ignoringOperand (x : α) : DecodeM α := do
  skipOperand
  pure x

def condOf (code : Nat) : Cond :=
  [Cond.overflow, .noOverflow, .below, .aboveOrEqual, .equal, .notEqual, .belowOrEqual, .above,
   .negative, .nonNegative, .parityEven, .parityOdd, .less, .greaterOrEqual,
   .lessOrEqual].getD code .greater

def cond : DecodeM Cond := do return condOf ((← head).opcode.field 0 4)

/-! ## The two bits of APX: a new destination (ND) and no flags (NF) -/

def apxBit (f : PrefixField) (on : Bool) : DecodeM Bool := do
  if on then do
    require (← has .apxNciNddNf)
    consume f
    pure true
  else pure false

def nd : DecodeM Bool := do apxBit .nd (← head).nd

/-- The top bit of the mask field. -/
def nf : DecodeM Bool := do apxBit .aaa ((← head).aaa == 4#3)

def flagEffect : DecodeM FlagEffect := do return if ← nf then .keep else .set

def ndd (same : DecodeM α) : DecodeM (Ndd α (RegMem sz)) := do
  if ← nd then do pure (.into (← vvvvGpr) (← rm)) else do pure (.inPlace (← same))

def gprDest : DecodeM (Ndd Gpr Gpr) := do
  if ← nd then do pure (.into (← vvvvGpr) (← regGpr)) else do pure (.inPlace (← regGpr))

def nddOperands (operands : TwoOperands sz) : DecodeM (Ndd (RmwOperands sz) (TwoOperands sz)) := do
  if ← nd then do pure (.into (← vvvvGpr) operands) else do pure (.inPlace (← inPlace operands))

