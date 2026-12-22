




















































         base := if noBase then none else some (.ofNumber (sib.field 0 3 + h.b))
         disp := ← displacement noBase 32 }
         index := if hasSib then some (sib.field 3 3 + h.x) else none
         scale := byTwoBits sib 6 .x1 .x2 .x4 .x8
    change fun d => { d with address := some m }
    changeHead fun h => { h with modrm := some m }
    consume .x4
    if Gpr.ofNumber (n + high) == .rsp then none else some (Index.mk (.ofNumber (n + high)) m.scale)
    let m ← if (← addressSize) == .b16 then modrmAddress16 else modrmAddress32
    let m ← parse Parser.byte
    pure .b8
    pure m
    pure m
    require (!(← isRegister))
    require (h.encoding == .legacy || !h.prefix66)
  /-- A part of the vector, with no broadcast. -/
  /-- All, half or a quarter of the vector, or one broadcast lane. -/
  /-- The whole vector, but 8 bytes at 128 bits. -/
  address : Option ModrmAddress
  base : Option Gpr
  bind m f := fun d => (m d).bind fun x => f x.1 x.2
  change fun d => { d with unused := d.unused.filter (· != f) }
  consume .v4
  consume f
  deriving DecidableEq
  deriving DecidableEq
  dialect : Dialect
  disp : Bits 64
  else parse (Parser.signed (if noBase || form == 2 then bits else 0))
  fun s => (strict s).orLenient d (lenient s)
  head : Head
  if (← in64BitMode) && !(← amd) then pure .b64 else stackOpSize
  if b then parse (.reserved d (.ret ())) else pure ()
  if base == some .rsp || base == some .rbp then .ss else .ds
  if form == 1 then do pure ((← parse (Parser.signed 8)) * Bits.ofNat 64 scale)
  if h.evexB then (broadcastBytes t).getD whole else whole
  if h.opcode.bit 0 then do pure (← opSize).size else do
  if ← hasEmbeddedRounding then pure 2 else do pure (← head).ll.toNat
  if ← isRegister then register else do pure (memory (← mem))
  index : Option Nat
  let base := [Gpr.rbx, .rbx, .rbp, .rbp, .rsi, .rdi, .rbp, .rbx][rm]?
  let d ← state
  let form := modOf (← modrm)
  let h ← head
  let h ← head
  let hasSib := rmOf (← modrm) == 4
  let high := (← head).x4
  let index := Bits.ofNat 5 (m.index.getD 0 + (← head).v4)
  let index := m.index.bind fun n =>
  let m ← modrmAddress
  let m ← modrmAddress
  let narrow := ((← dialect).mode.codeSize == .b16) != (← head).prefix66
  let noBase := modOf (← modrm) == 0 && rm == 6
  let noBase := modOf (← modrm) == 0 && sib.field 0 3 == 5
  let rm := rmOf (← modrm)
  let scale := dispScale d.head d.tuple
  let sib ← if hasSib then parse Parser.byte else modrm
  let siOrDi := [6, 7, 6, 7][rm]?
  let sz ← addressSize
  let sz ← opSize
  let whole := operandBytes (16 * 2 ^ h.ll.toNat) t
  match (← head).modrm with
  match (← head).prefix67, (← dialect).mode.codeSize with
  match (← state).address with
  mayReject d
  pure (if (← in64BitMode) && sz == .b32 then .b64 else sz)
  pure (if ← operand64 then .b64 else if narrow then .b16 else .b32)
  pure a := fun d => .ret (a, d)
  pure { ripRelative := noBase && (← in64BitMode) && !hasSib
  pure ⟨false, if noBase then none else base, siOrDi, .x1, ← displacement noBase 16⟩
  pure ⟨← dataSeg, .regs none none, ← parse (Parser.signed sz.bits), sz⟩
  pure ⟨← segFor m.base, if m.ripRelative then .rip else .regs m.base index, m.disp, ← addressSize⟩
  pure ⟨← segFor m.base, m.base, index, m.scale, m.disp, ← addressSize⟩
  require ((← addressSize) != .b16 && rmOf (← modrm) == 4)
  require (← amd)
  ripRelative : Bool
  scale : Scale
  tuple : TupleType
  unused : List PrefixField
  | .bytes n => n
  | .eighthMem => vector / 8
  | .full _ | .fullMem => vector
  | .full lane | .half lane | .quarter lane => some lane
  | .half _ | .halfMem => vector / 2
  | .movddup => if vector == 16 then 8 else vector
  | .quarter _ | .quarterMem => vector / 4
  | _ => none
  | bytes (n : Nat)
  | false, sz => pure sz
  | full (laneBytes : Nat)
  | fullMem | halfMem | quarterMem | eighthMem
  | half (laneBytes : Nat)
  | movddup
  | none => do
  | none => do
  | none => invalid
  | quarter (laneBytes : Nat)
  | some a => pure a
  | some m => pure m
  | some m => pure m
  | true, .b32 => pure .b16
  | true, _ => pure .b32
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Addresses -/
/-! ## Sizes -/
/-! Reading what follows the opcode. The ModRM byte and the address it starts are read when first
/-- `a`, `b`, `c` or `d`, chosen by the two bits of `x` that start at bit `lo`. -/
/-- A rule that processors that show `d` do not enforce. -/
/-- An address given as a bare constant. -/
/-- EVEX's `b` bit on a register operand turns the length bits into a rounding mode. -/
/-- Only AMD obeys the 66 prefix on near branches in 64-bit mode. APM 3 1.2.2. -/
/-- Some AMD processors ignore the field, although it is set. -/
/-- The displacement is not scaled. -/
/-- The low opcode bit picks between a byte and `opSize`. EVEX has no size prefix for a byte. -/
/-- The number of the stack pointer means no index. -/
/-- The parts of an address. The index may number a general or a vector register. -/
/-- The size of an EVEX memory operand, which scales a one-byte displacement. SDM 2A 2.7.5. -/
/-- What a one-byte displacement is multiplied by. -/
@[expose] public section
abbrev byTwoBits (x : Byte) (lo : Nat) (a b c d : α) : α := [a, b, c].getD (x.field lo 2) d
abbrev dispScale (h : Head) (t : TupleType) : Nat :=
abbrev TupleType.unscaled : TupleType := .bytes 1
abbrev usualSeg (base : Option Gpr) : Seg :=
def addressSize : DecodeM Size16Up := do
def amd : DecodeM Bool := do return (← dialect).cpu.hasQuirk .amdEncodings
def amdMayIgnore (d : Choice) (f : PrefixField) : DecodeM Unit := do
def branchOpSize : DecodeM Size16Up := do
def broadcastBytes : TupleType → Option Nat
def change (f : DecodeState → DecodeState) : DecodeM Unit := fun d => .ret ((), f d)
def changeHead (f : Head → Head) : DecodeM Unit := change fun d => { d with head := f d.head }
def consume (f : PrefixField) : DecodeM Unit :=
def dataSeg : DecodeM Seg := segFor none
def DecodeM (α : Type) : Type := DecodeState → Parser (α × DecodeState)
def dialect : DecodeM Dialect := do return (← state).dialect
def displacement (noBase : Bool) (bits : Nat) : DecodeM (Bits 64) := do
def has (f : Feature) : DecodeM Bool := do return (← dialect).cpu.has f
def hasEmbeddedRounding : DecodeM Bool := do if (← head).evexB then isRegister else pure false
def head : DecodeM Head := do return (← state).head
def in64BitMode : DecodeM Bool := do return (← dialect).is64Bit
def invalid : DecodeM α := parse .invalid
def isRegister : DecodeM Bool := do return modOf (← modrm) == 3
def length : DecodeM Length := do return ([Length.v128, .v256].getD (← lengthCode) .v512)
def lengthCode : DecodeM Nat := do
def mayReject (d : Choice) : DecodeM Unit := parse (.mayReject d (.ret ()))
def mayRejectUnless (d : Choice) (ok : Bool) : DecodeM Unit := if ok then pure () else mayReject d
def mem : DecodeM Address := do
def modrm : DecodeM Byte := do
def modrmAddress : DecodeM ModrmAddress := do
def modrmAddress16 : DecodeM ModrmAddress := do
def modrmAddress32 : DecodeM ModrmAddress := do
def moffs : DecodeM Address := do
def operand64 : DecodeM Bool := do return (← in64BitMode) && (← head).w
def operandBytes (vector : Nat) : TupleType → Nat
def opSize : DecodeM Size16Up := do
def opSize32or64 : DecodeM Size32Up := do return if ← operand64 then .b64 else .b32
def opSizeOrByte : DecodeM Size := do
def orInvalid : Option α → DecodeM α
def orLenient (d : Choice) (strict lenient : DecodeM α) : DecodeM α :=
def parse (p : Parser α) : DecodeM α := fun d => p.bind fun a => .ret (a, d)
def regOrMem (register : DecodeM α) (memory : Address → α) : DecodeM α := do
def require (ok : Bool) : DecodeM Unit := if ok then pure () else invalid
def reservedIf (d : Choice) (b : Bool) : DecodeM Unit :=
def segFor (base : Option Gpr) : DecodeM Seg := do return (← head).seg.getD (usualSeg base)
def skipOperand : DecodeM Unit := regOrMem (pure ()) fun _ => ()
def stackOpSize : DecodeM Size16Up := do
def state : DecodeM DecodeState := fun d => .ret (d, d)
def tableOpSize : DecodeM Size16Up := do if ← in64BitMode then pure .b64 else opSize
def unmodelled : DecodeM α := parse .unmodelled
def vexLength : DecodeM VexLength := do return if (← lengthCode) == 0 then .v128 else .v256
def vsib : DecodeM Vsib := do
end DecodeM
end X86.Decode
inductive PrefixField | lock | x4 | vvvv | v4 | aaa | z | evexB | nd
inductive TupleType
instance : Monad DecodeM where
module
namespace DecodeM
namespace X86.Decode
needed. A prefix field that no operand uses must be clear. -/
open Insn
public import X86.Config.Quirk
public import X86.Decode.Head
structure DecodeState where
structure ModrmAddress where
variable {α : Type}
