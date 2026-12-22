



















    consume .lock
    DecodeM Arithmetic := do
    let toReg := do return CfcmovOperands.toReg (← rmGpr) (.reg (.low r))
    pure (.cfcmovcc c sz (← regOrMem toReg (.toMem · r)))
    rm
  consume .aaa
  consume .nd
  else do pure (.imulImm sz (← regGpr) (← rm) (← factor sz.size) (← flagEffect))
  else do pure (.setcc (← cond) (← rm))
  if (← nd) && (← isRegister) then do pure (.setzucc (← cond) (← rmGpr))
  if (← nd) && sz == .b16 then do pure (.imulzu (← regGpr) (← rm) (← factor .b16) (← flagEffect))
  if ← isRegister then rm else do
  let code := 8 * v.field 4 1 + (← head).aaa.toNat
  let first ← vvvvGpr
  let offset ← unsigned sz.bits
  let premise := (List.lookup code [(10, .always), (11, .never)]).getD (.cond (condOf code))
  let r ← regGpr
  let second ← rmGpr
  let src ← regGpr
  let sz ← opSizeOrByte
  let v := ~~~Bits.ofNat 5 (← vvvvNumber)
  match ← nd, ← nf with
  orInvalid (List.lookup (regOf (← modrm)) [(0, .es), (2, .ss), (3, .ds), (4, .fs), (5, .gs)])
  pure (.imm (← unsigned 16) offset)
  pure (first, second)
  pure (if (← head).prefix3E && (← dataSeg) == .ds then .noTrack else .tracked)
  pure (if sz == .b8 then .b8 else if sz == .b16 then .b16 else .b32)
  pure ⟨premise, v.bit 3, v.bit 2, v.bit 1, v.bit 0⟩
  regOrMem (do return .movbeLoad sz (← rmGpr) (.reg (.low src))) (.movbeStore sz · src)
  require ((← head).nd && first != .rsp && second != .rsp)
  | .b16 => .b8
  | .b32 => .b16
  | .b64 => .b32
  | false, false => do return .cfcmovcc c sz (.toReg r (← rm))
  | false, true => do
  | true, false => do return .cmovcc c sz (.into (← vvvvGpr) r) (← rm)
  | true, true => do return .cfcmovcc c sz (.select (← vvvvGpr) r (← rm))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Readers that only a few general-purpose instructions use. -/
/-- `vvvv` holds the default flags value (dfv); its fifth bit and the mask hold the condition.
/-- In map 4 ND and NF select one of four moves. APX 3.1.3.2.2. -/
/-- Memory is always locked, so the prefix changes nothing. -/
/-- Prefix 3E exempts a branch unless another prefix selects the segment. SDM 1 18.3.1. -/
/-- REPNE repeats like REP where nothing is compared. -/
/-- The register form, which only EVEX has, swaps into the `rm` register. -/
/-- Two registers other than RSP. APX 3.1.3.1.1. -/
@[expose] public section
APX 3.1.3.2.1. -/
def bitIndex {sz : Size} : DecodeM (RegImm sz) := immSource do return Bits.zext sz.bits (← imm8)
def dfv : DecodeM Guard := do
def exchanged {sz : Size} : DecodeM (RegMem sz) := do
def farConstant (sz : Size) : DecodeM (FarPointer sz) := do
def halfOf : Size16Up → Size32Down
def loadableSeg : DecodeM LoadableSeg := do
def movbeStore (sz : Size16Up) : DecodeM Move := do
def multiplyBy (factor : (sz : Size) → DecodeM (Bits sz.bits)) (sz : Size16Up) :
def portSize : DecodeM Size32Down := do
def promotedMove (c : Cond) (sz : Size16Up) : DecodeM Move := do
def registerPair : DecodeM (Gpr × Gpr) := do
def rep : DecodeM Rep := do return (← head).rep
def segReg : DecodeM Seg := do orInvalid [Seg.es, .cs, .ss, .ds, .fs, .gs][regOf (← modrm)]?
def setOrSetzu : DecodeM BitOps := do
def times : DecodeM Times := do return if (← rep) == .none then .once else .counted
def tracking : DecodeM Tracking := do
end X86.Decode
module
namespace X86.Decode
open Insn DecodeM Field
public import X86.Decode.Field
public import X86.Syntax.General
