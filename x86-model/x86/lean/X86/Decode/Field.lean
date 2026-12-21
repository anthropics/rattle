
















































































    (do return .evex (← floatScalar rounding))
    (do return .evex (← length) (← masking) (← vecReg) (← last))
    (do return .evex (← length) (← masking) (← vecReg) (← vvvvVec) (← last))
    (do return .evex (← length) (← vecReg) (← vvvvVec) (← vecMem))
    (do return .evex (← mask) (← dst) (← vvvvVec) (← src))
    (do return .evex (← masking) (← vecReg) (← vvvvVec) (← last))
    (do return .vex (← vecReg) (← vvvvVec) (← vecMem))
    (do return .vex (← vexLength) (← vecReg) (← vecMem))
    (do return .vex (← vexLength) (← vecReg) (← vvvvVec) (← vecMem))
    (do return .vex (← vexLength) (← vecReg) (← vvvvVec) (← vecMem))
    consume .evexB
    consume .evexB
    consume .z
    consume f
    let high := if (← head).rex then none else List.lookup n highBytes
    let highBytes := [(4, HighByte.ah), (5, .ch), (6, .dh), (7, .bh)]
    let n ← number
    pure ((high.map .high).getD (.low (.ofNumber n)))
    pure (.zero (← orInvalid (← maskField)))
    pure (lane (← mem))
    pure (meaning (RoundMode.ofBits (← head).ll))
    pure true
    require (← has .apxNciNddNf)
   .lessOrEqual].getD code .greater
   .negative, .nonNegative, .parityEven, .parityOdd, .less, .greaterOrEqual,
  [Cond.overflow, .noOverflow, .below, .aboveOrEqual, .equal, .notEqual, .belowOrEqual, .above,
  byEncoding (do return .legacy (← dst) (← src)) (do return .vex (← dst) (← vvvvVec) (← src))
  byEncoding (do return .legacy (← vecMem)) (do return .vex (← vecMem))
  byEncoding (do return .legacy (← vecReg) (← vecMem))
  byEncoding (do return .legacy (← vecReg) (← vecMem))
  byEncoding (do return .legacy (← vecReg) (← vecMem))
  byEncoding (do return .legacy (← vecReg) (← vecMem))
  byEncoding (pure .legacy) (do return .vex (← vexLength)) (do return .evex (← length) (← mask))
  consume .aaa
  consume .lock
  consume .v4
  consume .vvvv
  else do pure (((← maskField).map .merge).getD .none)
  else do pure (.mem (← form mergeMask) (← mem) (← vecReg))
  else do pure (.mem (← mem) (← right))
  else do pure (whole (← mem))
  else pure .mxcsr
  else pure false
  if (← head).z then do
  if b.bit 2 then none else some (RoundMode.ofBits (b.slice 0 2))
  if d.head.evexB && (broadcastBytes d.tuple).isSome then do
  if on then do
  if ← hasEmbeddedRounding then do
  if ← isMmx then do pure (.mmx (← mmxReg) (← mmxMem)) else do pure (.vec (← operands))
  if ← isRegister then do pure (.reg (← form masking) (← vecRm) (← vecReg))
  if ← isRegister then do pure (.reg (← rmReg) (asSource (← right)))
  if ← isRegister then do pure (.reg (← rmReg)) else do pure (.mem (← lock) (← mem))
  if ← isRegister then do pure (.reg (← rounding) (← vecRm)) else memOrBroadcast .mem .broadcast
  if ← isRegister then do pure (.reg (← vecRm)) else memOrBroadcast .mem .broadcast
  if ← nd then do pure (.into (← vvvvGpr) (← regGpr)) else do pure (.inPlace (← regGpr))
  if ← nd then do pure (.into (← vvvvGpr) (← rm)) else do pure (.inPlace (← same))
  if ← nd then do pure (.into (← vvvvGpr) operands) else do pure (.inPlace (← inPlace operands))
  inPlace (← rmOperands right)
  let b ← imm8
  let d ← state
  let g ← gpr (registerOnly rmNumber)
  let h ← head
  let h ← head
  let low ← belowEight (pure (if (← dialect).apx then n % 16 else n))
  let masks := [(1, Writemask.k1), (2, .k2), (3, .k3), (4, .k4), (5, .k5), (6, .k6), (7, .k7)]
  let n ← number
  let n ← number
  let n ← regNumber
  maskField
  match (← head).encoding with
  mayRejectUnless .apxMaskIgnored (n <ᵇ 16)
  mayRejectUnless .highMaskIgnored (n <ᵇ 8)
  number
  pure ((← rmNumber) % 16 + if h.encoding == .evex then 2 * h.x else 0))
  pure (.ofNumber n)
  pure (Bits.ofNat 3 n)
  pure (if (← head).lock then .locked else .unlocked)
  pure (if g == .rsp && h.encoding == .evex && h.x != 0 && (← amd) then .anyRsp else .reg g)
  pure (List.lookup (← head).aaa.toNat masks)
  pure b
  pure low
  pure x
  pure ⟨← length, ← mergeMask, ← maskReg, ← vvvvVec, ← last⟩
  pure ⟨← threeBits 0⟩
  reachable ((← head).vvvv + (← head).v4)
  regOrMem (do return .reg (← rounding) (← vecRm)) .mem
  require (!(← head).z)
  require (n <ᵇ 16 || (← dialect).apx)
  require (n <ᵇ 8 || ((← head).encoding == .vex && (← amd)))
  require (← isRegister)
  require (← isRegister)
  reservedIf d (b >>> used != 0#8)
  skipOperand
  | .b8, number => do
  | .evex => evex
  | .imm v => .imm v
  | .legacy => legacy
  | .mem dst src => do return .mem (← lock) dst src
  | .reg dst src => pure (.reg dst src)
  | .reg r => .reg r
  | .vex => vex
  | _, number => do return .low (← gpr number)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Integer operands -/
/-! ## Register numbers -/
/-! ## The two bits of APX: a new destination (ND) and no flags (NF) -/
/-! ## Vector operands -/
/-! Readers for the operand types. `reg` and `rm` are the two fields of the ModRM byte, and `vvvv`
/-- A field of zero means no mask. -/
/-- A register named by the high half of an immediate byte (/is4). -/
/-- An immediate byte whose bits from `used` up are reserved. -/
/-- At most four bytes, sign-extended. -/
/-- Byte registers 4 to 7 without REX are the high bytes. -/
/-- EVEX.b may select embedded rounding ({er}). -/
/-- EVEX.b may suppress all exceptions ({sae}). -/
/-- EVEX.X is the fifth bit, not the B4 of APX. APX 3.1.2.3.3. -/
/-- For a conversion of 32-bit integers to doubles, which is exact: the mode is ignored. -/
/-- In VEX some AMD processors ignore the fourth bit. AMD erratum 1332. -/
/-- One byte, sign-extended. -/
/-- REX2 does not reach the upper vector registers. -/
/-- The mode in an immediate byte; bit 2 defers to MXCSR. -/
/-- The operand bytes are read and dropped. -/
/-- The top bit of the mask field. -/
/-- With APX the fifth bit is invalid or ignored. APX 3.1.2.3.3. -/
/-- With EVEX.X set, AMD may misread RSP. AMD erratum 1513. -/
/-- Zeroing needs a mask register. -/
@[expose] public section
def apxBit (f : PrefixField) (on : Bool) : DecodeM Bool := do
def asSource : RegImm sz → RegMemImm sz
def belowEight (number : DecodeM Nat) : DecodeM (Bits 3) := do
def byEncoding (legacy vex evex : DecodeM α) : DecodeM α := do
def byteImm : DecodeM (RegImm sz) := immSource (signedImm8 sz)
def cond : DecodeM Cond := do return condOf ((← head).opcode.field 0 4)
def condOf (code : Nat) : Cond :=
def controlByte (d : Choice) (used : Nat) : DecodeM Byte := do
def embedded (meaning : RoundMode → Rounding) : DecodeM Rounding := do
def encoding : DecodeM Encoding := do return (← head).encoding
def er : DecodeM Rounding := embedded .static
def flagEffect : DecodeM FlagEffect := do return if ← nf then .keep else .set
def floatScalar (rounding : DecodeM Rounding) : DecodeM FloatScalar :=
def floatSource (rounding : DecodeM Rounding) : DecodeM FloatSource := do
def form (mask : DecodeM α) : DecodeM (VecForm α) :=
def fullImm : DecodeM (RegImm sz) := immSource (imm sz)
def gpr (number : DecodeM Nat) : DecodeM Gpr := do
def gprDest : DecodeM (Ndd Gpr Gpr) := do
def gprMem : DecodeM GprMem := regOrMem vectorGpr .mem
def ignoredEr : DecodeM Rounding := embedded fun _ => .mxcsr
def ignoringOperand (x : α) : DecodeM α := do
def imm (sz : Size) : DecodeM (Bits sz.bits) := do return Bits.zext sz.bits (← signedFor sz)
def imm8 : DecodeM (Bits 8) := unsigned 8
def immSource (v : DecodeM (Bits sz.bits)) : DecodeM (RegImm sz) := do return .imm (← v)
def inPlace : TwoOperands sz → DecodeM (RmwOperands sz)
def is4 : DecodeM VReg := vec (do reachable ((← imm8).field 4 4))
def isMmx : DecodeM Bool := do return (← head).encoding == .legacy && (← head).mandatory == .np
def lock : DecodeM Lock := do
def maskField : DecodeM (Option Writemask) := do
def masking : DecodeM Masking := do
def maskOperands (last : DecodeM α) : DecodeM (MaskOperands α) := do
def maskOrTileReg : DecodeM (Bits 3) := do
def maskReg : DecodeM KReg := do return ⟨← maskOrTileReg⟩
def maskRm : DecodeM KReg := do return ⟨← belowEight (registerOnly do return rmOf (← modrm))⟩
def memOrBroadcast (whole lane : Address → α) : DecodeM α := do
def merged (mask : DecodeM α) (dst : DecodeM VReg) (src : DecodeM β) : DecodeM (Merged α β) :=
def mergeInto (src : DecodeM β) : DecodeM (Merged Unit β) := merged (pure ()) vecReg src
def mergeMask : DecodeM (Option Writemask) := do
def mmxMem : DecodeM MmxMem := regOrMem (do return .reg ⟨← threeBits 0⟩) .mem
def mmxReg : DecodeM MReg := do return ⟨← threeBits 3⟩
def mmxRm : DecodeM MReg := do
def modeIn (b : Byte) : Option RoundMode :=
def nd : DecodeM Bool := do apxBit .nd (← head).nd
def ndd (same : DecodeM α) : DecodeM (Ndd α (RegMem sz)) := do
def nddOperands (operands : TwoOperands sz) : DecodeM (Ndd (RmwOperands sz) (TwoOperands sz)) := do
def nf : DecodeM Bool := do apxBit .aaa ((← head).aaa == 4#3)
def noEr : DecodeM Rounding := pure .mxcsr
def opcodeGpr : DecodeM Gpr := gpr opcodeNumber
def opcodeNumber : DecodeM Nat := do return (← head).opcode.field 0 3 + (← head).b
def opcodeReg : DecodeM (Reg sz) := register sz opcodeNumber
def opSize16or32 : DecodeM Size16To32 := do return if (← opSize) == .b16 then .b16 else .b32
def orMmx (operands : DecodeM α) : DecodeM (OrMmx α) := do
def packed (last : DecodeM α) : DecodeM (Packed α) :=
def reachable (n : Nat) : DecodeM Nat := do return if ← in64BitMode then n else n % 8
def reg : DecodeM (Reg sz) := register sz regNumber
def regGpr : DecodeM Gpr := gpr regNumber
def register : (sz : Size) → DecodeM Nat → DecodeM (Reg sz)
def registerOnly (number : DecodeM Nat) : DecodeM Nat := do
def regMem16 : DecodeM RegMem16 := regOrMem (do return .reg (← opSize) (← rmGpr)) .mem
def regNumber : DecodeM Nat := do return regOf (← modrm) + (← head).r
def regSource : DecodeM (RegImm sz) := do return .reg (← reg)
def rm : DecodeM (RegMem sz) := regOrMem (do return .reg (← rmReg)) .mem
def rmGpr : DecodeM Gpr := gpr rmNumber
def rmNumber : DecodeM Nat := do return rmOf (← modrm) + (← head).b
def rmOperands (right : DecodeM (RegImm sz)) : DecodeM (TwoOperands sz) := do
def rmReg : DecodeM (Reg sz) := register sz (registerOnly rmNumber)
def rmSource : DecodeM (RegMemImm sz) := regOrMem (do return .reg (← rmReg)) .mem
def rmwDest : DecodeM (RmwDest sz) := do
def rmwOperands (right : DecodeM (RegImm sz)) : DecodeM (RmwOperands sz) := do
def sae : DecodeM Rounding := embedded fun _ => .sae
def scalar (last : DecodeM α) : DecodeM (Scalar α) :=
def scalarSource (rounding : DecodeM Rounding) : DecodeM ScalarSource :=
def signedFor (sz : Size) : DecodeM (Bits 64) := parse (Parser.signed (min sz.bits 32))
def signedImm8 (sz : Size) : DecodeM (Bits sz.bits) := do return Bits.zext sz.bits (← signedFor .b8)
def threeBits (lo : Nat) : DecodeM (Bits 3) := do return (← modrm).slice lo 3
def unary (last : DecodeM α) : DecodeM (Unary α) :=
def unmasked : DecodeM Unmasked :=
def unsigned (n : Nat) : DecodeM (Bits n) := do return Bits.zext n (← parse (Parser.unsigned n))
def vec (number : DecodeM Nat) : DecodeM VReg := do return Bits.ofNat 5 (← number)
def vecDest : DecodeM VecDest := do
def vecMem : DecodeM VecMem := regOrMem (do return .reg (← vecRm)) .mem
def vecReg : DecodeM VReg := vec do return (← regNumber) % if (← head).rex2 then 16 else 32
def vecRm : DecodeM VReg := vec (registerOnly do
def vecSource : DecodeM VecSource := do
def vectorGpr : DecodeM GprMem := do
def vvvvGpr : DecodeM Gpr := gpr vvvvNumber
def vvvvMask : DecodeM KReg := do return ⟨← belowEight vvvvNumber⟩
def vvvvNumber : DecodeM Nat := do
def vvvvVec : DecodeM VReg := vec vvvvNumber
end Field
end X86.Decode
is the register named in a VEX or EVEX prefix. -/
module
namespace Field
namespace X86.Decode
open DecodeM
open Insn
public import X86.Decode.DecodeM
public import X86.Syntax.General
variable {α β : Type} {sz : Size}
