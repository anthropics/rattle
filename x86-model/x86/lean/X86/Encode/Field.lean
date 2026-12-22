






















































































    else if r.number / 4 == 1 then .withRex r.number else .plain r.number
    if sz != .b8 then gpr r
    if v.toNat <ᵇ 8 then blank else needing (.holds .only64)]
    join [addressSize a.addressSize, dataSeg a.seg, signed a.addressSize.bits a.disp]
    join [encoding .evex, length l, masking k, vecReg dst, vvvvVec left, last right]
    join [encoding .evex, length l, vecReg dst, vvvvVec left, vecMem right]
    join [encoding .evex, masking k, vecReg dst, vvvvVec left, last right]
    join [encoding .vex, vexLength l, vecReg dst, vvvvVec left, vecMem right]
    join [encoding .vex, vexLength l, vecReg dst, vvvvVec left, vecMem right]
    Merged α β → Operands
    seg := some a.seg, rm := some (.vsib a.base a.index.toNat a.scale a.disp) }
  join [imm8 (byte (16 * v.toNat)), require (v.toNat <ᵇ 16),
  join [length x.length, mergeMask x.mask, maskReg x.dst, vvvvVec x.left, last x.right]
  join [rmOperands right (unlocked x), inPlace x]
  join [unsigned (v.zext bits), require ((v.zext bits).zext n == v)]
  match a.origin with
  match signedBytes bits v with
  { addressSize a.addressSize with seg := some a.seg, rm := some (.mem a.origin a.disp false) }
  { blank with rm := some (.inOpcode r), low := r.number % 8 }
  { join [require (a.addressSize != .b16), addressSize a.addressSize] with
  | .above => 7
  | .aboveOrEqual => 3
  | .ah => 4
  | .anyRsp => { inRm (.vec 20) with needs := [.holds .amd] }
  | .b16 => opSize .b16
  | .b16 => opSize16or32 .b16
  | .b16 => { needing (.holds .not64) with addressSize := some .b16 }
  | .b16 => { opSize .b16 with low := 1 }
  | .b16 => { opSize .b16 with needs := [.either .not64 .amd] }
  | .b32 => needing (.holds (.w .size32))
  | .b32 => opSize16or32 .b32
  | .b32 => { blank with addressSize := some .b32 }
  | .b32 => { opSize .b32 with low := 1 }
  | .b32 => { opSize .b32 with needs := [.holds .not64] }
  | .b64 => needing (.holds .only64)
  | .b64 => needing (.holds .only64)
  | .b64 => opSize .b64
  | .b64 => { needing (.holds .only64) with addressSize := some .b64 }
  | .b64 => { needing (.holds .only64) with w := true }
  | .b64 => { opSize .b64 with low := 1 }
  | .b8 => blank
  | .below => 2
  | .belowOrEqual => 6
  | .bh => 7
  | .broadcast a => broadcast a
  | .broadcast a => broadcast a
  | .ch => 5
  | .dh => 6
  | .equal => 4
  | .evex k d left s => join [encoding .evex, mask k, dst d, vvvvVec left, src s]
  | .evex k dst left right =>
  | .evex l dst left right =>
  | .evex l k => join [encoding .evex, length l, mask k]
  | .evex l k dst left right =>
  | .evex l k dst src => join [encoding .evex, length l, masking k, vecReg dst, last src]
  | .evex src => join [encoding .evex, floatScalar rounding src]
  | .greater => 15
  | .greaterOrEqual => 13
  | .high r => .noRex (highNumber r)
  | .imm _ => impossible
  | .imm _ => impossible
  | .imm v => write v
  | .inPlace dst => regGpr dst
  | .inPlace x => inPlace x
  | .inPlace x => same x
  | .inPlace x => unlocked x
  | .into _ x => x
  | .into dst _ => join [nd, vvvvGpr dst]
  | .into dst left => join [nd, vvvvGpr dst, regGpr left]
  | .into dst src => join [nd, vvvvGpr dst, rm src]
  | .keep => nf
  | .legacy => join [encoding .legacy]
  | .legacy d s => join [encoding .legacy, dst d, src s]
  | .legacy dst right => join [encoding .legacy, vecReg dst, vecMem right]
  | .legacy dst right => join [encoding .legacy, vecReg dst, vecMem right]
  | .legacy dst right => join [encoding .legacy, vecReg dst, vecMem right]
  | .legacy dst src => join [encoding .legacy, vecReg dst, vecMem src]
  | .legacy src => join [encoding .legacy, vecMem src]
  | .less => 12
  | .lessOrEqual => 14
  | .low r =>
  | .mem _ => impossible
  | .mem _ dst src => .mem dst src
  | .mem a => mem a
  | .mem a => mem a
  | .mem a => mem a
  | .mem a => mem a
  | .mem a => mem a
  | .mem a => mem a
  | .mem a => mem a
  | .mem a => mem a
  | .mem a => mem a
  | .mem f dst src => join [form mergeMask f, mem dst, vecReg src]
  | .mem l _ _ => lock l
  | .mem l a => join [lock l, mem a]
  | .mem left r => join [mem left, right r]
  | .merge k => mergeMask (some k)
  | .mmx dst src => join [needing .mmx, mmxReg dst, mmxMem src]
  | .mxcsr => blank
  | .negative => 8
  | .none => blank
  | .nonNegative => 9
  | .noOverflow => 1
  | .notEqual => 5
  | .overflow => 0
  | .parityEven => 10
  | .parityOdd => 11
  | .reg _ (.mem _) => impossible
  | .reg _ => impossible
  | .reg _ _ => blank
  | .reg dst src => .reg dst src
  | .reg f dst src => join [form masking f, vecRm dst, vecReg src]
  | .reg left (.imm v) => join [rmReg left, right (.imm v)]
  | .reg left (.reg r) => join [rmReg left, right (.reg r)]
  | .reg m => mmxRm m
  | .reg r => reg r
  | .reg r => rmGpr r
  | .reg r => rmReg r
  | .reg r => rmReg r
  | .reg r => rmReg r
  | .reg r v => join [rounding r, vecRm v]
  | .reg r v => join [rounding r, vecRm v]
  | .reg s r => join [opSize s, rmGpr r]
  | .reg v => vecRm v
  | .reg v => vecRm v
  | .regs none none =>
  | .sae => { blank with rounding := some .sae }
  | .set => blank
  | .static mode => { blank with rounding := some (.static mode) }
  | .vec x => join [needing .notMmx, operands x]
  | .vex d left s => join [encoding .vex, dst d, vvvvVec left, src s]
  | .vex dst left right => join [encoding .vex, vecReg dst, vvvvVec left, vecMem right]
  | .vex l => join [encoding .vex, vexLength l]
  | .vex l dst left right =>
  | .vex l dst left right =>
  | .vex l dst src => join [encoding .vex, vexLength l, vecReg dst, vecMem src]
  | .vex src => join [encoding .vex, vecMem src]
  | .zero k => { mergeMask (some k) with zeroing := true }
  | _ => impossible
  | _ => impossible
  | none => 4#8
  | none => impossible
  | r => noEr r
  | r => noEr r
  | r => vectorGpr r
  | s => stackOpSize s
  | s => { opSize s with needs := [.holds .not64] }
  | some bytes => { blank with imm := bytes }
  | some mode => mode.toBits.zext 8
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Addresses -/
/-! ## Integer operands -/
/-! ## Sizes -/
/-! ## The two bits of APX -/
/-! ## Vector operands -/
/-! Writers for the operand types. Each undoes the reader of the same name in `Decode`. -/
/-- `anyRsp` is RSP with EVEX.X set, which are the bits of vector register 20. -/
/-- For the shapes that have no EVEX form. -/
/-- Operands for instructions that ignore them. -/
/-- The low bits of `v`, if the others are clear. -/
/-- What the operands add to their `sources`. -/
@[expose] public section
def addressSize : Size16Up → Operands
def anyMemory : Operands := memoryAt (.regs (some .rbx) none)
def anyRegister : Operands := { blank with rm := some (.reg (.plain 0)) }
def branchOpSize : Size16Up → Operands
def broadcast (a : Address) : Operands := { mem a with broadcast := true }
def byteImm : RegImm sz → Operands := immSource (signedImm8 sz)
def cond (c : Cond) : Operands := { blank with low := condCode c }
def condCode : Cond → Nat
def dataSeg (s : Seg) : Operands := { blank with seg := some s }
def encoding (e : Encoding) : Operands := needing (.encoding e)
def er : Rounding → Operands
def flagEffect : FlagEffect → Operands
def floatScalar (rounding : Rounding → Operands) : FloatScalar → Operands
def floatSource (rounding : Rounding → Operands) : FloatSource → Operands
def form (mask : α → Operands) : VecForm α → Operands
def fullImm : RegImm sz → Operands := immSource (imm sz)
def gpr (r : Gpr) : RegField := .gpr r.number
def gprDest : Ndd Gpr Gpr → Operands
def gprMem : GprMem → Operands
def highNumber : HighByte → Nat
def ignoredEr : Rounding → Operands := noEr
def imm (sz : Size) (v : Bits sz.bits) : Operands := signed (min sz.bits 32) v
def imm8 (v : Byte) : Operands := unsigned v
def immSource (write : Bits sz.bits → Operands) : RegImm sz → Operands
def impossible : Operands := needing .impossible
def inOpcode (r : RegField) : Operands :=
def inPlace : RmwOperands sz → Operands
def inReg (r : RegField) : Operands := { blank with reg := some r }
def inRm (r : RegField) : Operands := { blank with rm := some (.reg r) }
def invalid (_ : α) : Operands := impossible
def inVvvv (r : RegField) : Operands := { blank with vvvv := some r }
def is4 (v : VReg) : Operands :=
def length (l : Length) : Operands := { blank with length := some l }
def lock (l : Lock) : Operands := { blank with lock := l == .locked }
def masking : Masking → Operands
def maskOperands (last : α → Operands) (x : MaskOperands α) : Operands :=
def maskReg (k : KReg) : Operands := inReg (.plain k.number.toNat)
def maskRm (k : KReg) : Operands := inRm (.plain k.number.toNat)
def mem (a : Address) : Operands :=
def memoryAt (origin : AddrOrigin) : Operands := { blank with rm := some (.mem origin 0#64 false) }
def merged (mask : α → Operands) (dst : VReg → Operands) (src : β → Operands) :
def mergeInto (src : β → Operands) : Merged Unit β → Operands := merged nothing vecReg src
def mergeMask (k : Option Writemask) : Operands := { blank with mask := k.map (·.reg.number) }
def mmxMem : MmxMem → Operands
def mmxReg (m : MReg) : Operands := inReg (.plain m.number.toNat)
def mmxRm (m : MReg) : Operands := inRm (.plain m.number.toNat)
def modeByte : Option RoundMode → Byte
def moffs (a : Address) : Operands :=
def narrowed {n : Nat} (bits : Nat) (v : Bits n) : Operands :=
def nd : Operands := { needing (.holds (.has .apxNciNddNf)) with nd := true }
def ndd (same : α → Operands) : Ndd α (RegMem sz) → Operands
def nddOperands : Ndd (RmwOperands sz) (TwoOperands sz) → Operands
def needing (n : Need) : Operands := { blank with needs := [n] }
def nf : Operands := { needing (.holds (.has .apxNciNddNf)) with mask := some 4#3 }
def noEr : Rounding → Operands
def nothing (_ : Unit) : Operands := blank
def opcodeGpr (r : Gpr) : Operands := inOpcode (gpr r)
def opcodeReg (r : Reg sz) : Operands := inOpcode (register r)
def opSize : Size16Up → Operands
def opSize16or32 (s : Size16To32) : Operands := { blank with size := some s }
def opSize32or64 : Size32Up → Operands
def opSizeOrByte : Size → Operands
def orMmx (operands : α → Operands) : OrMmx α → Operands
def packed (last : α → Operands) : Packed α → Operands
def reg (r : Reg sz) : Operands := inReg (register r)
def regGpr (r : Gpr) : Operands := inReg (gpr r)
def register : Reg sz → RegField
def regMem16 : RegMem16 → Operands
def regSource : RegImm sz → Operands
def require (ok : Bool) : Operands := if ok then blank else impossible
def rm : RegMem sz → Operands
def rmGpr (r : Gpr) : Operands := inRm (gpr r)
def rmOperands (right : RegImm sz → Operands) : TwoOperands sz → Operands
def rmReg (r : Reg sz) : Operands := inRm (register r)
def rmSource : RegMemImm sz → Operands
def rmwDest : RmwDest sz → Operands
def rmwOperands (right : RegImm sz → Operands) (x : RmwOperands sz) : Operands :=
def sae : Rounding → Operands
def scalar (last : α → Operands) : Scalar α → Operands
def scalarSource (rounding : Rounding → Operands) : ScalarSource → Operands
def signed {n : Nat} (bits : Nat) (v : Bits n) : Operands :=
def signedFor (sz : Size) (v : Bits 64) : Operands := signed (min sz.bits 32) v
def signedImm8 (sz : Size) (v : Bits sz.bits) : Operands := signed 8 v
def sources : Ndd (RmwOperands sz) (TwoOperands sz) → TwoOperands sz
def stackOpSize : Size16Up → Operands
def tableOpSize : Size16Up → Operands
def unary (last : α → Operands) : Unary α → Operands
def unlocked : RmwOperands sz → TwoOperands sz
def unmasked : Unmasked → Operands
def unsigned {n : Nat} (v : Bits n) : Operands := { blank with imm := v.toBytes }
def vecDest : VecDest → Operands
def vecMem : VecMem → Operands
def vecReg (v : VReg) : Operands := inReg (.vec v.toNat)
def vecRm (v : VReg) : Operands := inRm (.vec v.toNat)
def vecSource : VecSource → Operands
def vectorGpr : GprMem → Operands
def vexLength (l : VexLength) : Operands := length l.length
def vsib (a : Vsib) : Operands :=
def vvvvGpr (r : Gpr) : Operands := inVvvv (gpr r)
def vvvvMask (k : KReg) : Operands := inVvvv (.plain k.number.toNat)
def vvvvVec (v : VReg) : Operands := inVvvv (.vec v.toNat)
end X86.Encode
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.Form
public import X86.Syntax.VecShape
variable {α β : Type} {sz : Size}
