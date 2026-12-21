





















      cf := b.bit (2 * n - k), af := false, of := top a 0 != top a 1 }
      cf := b.bit (k - n - 1), af := false, of := top a 0 != b.bit (n - k) }
      cf := false, af := true, of := k ≤ᵇ n && (k <ᵇ n && top a k) != top a (k - 1) }
    else [lane ^^^ 1, lane, 4 + lane, lane ^^^ 3, lane ^^^ 2, 4 + (lane ^^^ 2)]
    if x 0 == 0 then none else some (if chip.isIntel then x 1 else 0)
    let x := longShift .right b b k
    Option Nat :=
    some ((Bits.ofNat 64 (x 0)).splice (x 3) (Bits.ofNat (fieldWidth (x 2)) (x 1))).toNat
    { resultFlags (longShift .left b a k) f with
    { resultFlags (longShift .left b b k) f with
    { resultFlags (longShift .right b a k) f with
    { resultFlags x f with cf := false, af := true, of := top x 0 != top x 1 }
  (longShift direction (Bits.ofNat 16 fill) (Bits.ofNat 16 next) k).toNat
  (order.map term).find? fun x => Ieee.isNan (Ieee.unpack t Mxcsr.initial (Bits.ofNat t.width x))
  direction.shiftIn fill next (k - n)
  else amdFlags ([Chip.zen1, .zen2, .zen3].contains chip) f a b (x 4) u
  if 9 <ᵇ a.field 0 4 || f.af then step else 0
  if chip.isIntel then intelFlags f a b (x 4) u
  let a := Bits.ofNat (x 1) (x 2)
  let b := Bits.ofNat (x 1) (x 3)
  let f := Flags.ofBits (Bits.ofNat 64 (x 0))
  let index := Bits.ofNat 8 (if x.toNat == 0 then 0 else start.firstSet x)
  let next := if chip.isIntel then a else fill
  let order := if width == 64 then [lane, lane ^^^ 1, 2 + lane]
  let t := if width == 32 then Ieee.single else Ieee.double
  lowDigitStep 6 a f + (if 0x99 <ᵇ a.toNat || f.cf then 0x60 else 0)
  match u with
  { cleared f with pf := (resultFlags index f).pf }
  | .aaa => lowDigitFlags (a + Bits.ofNat n (lowDigitStep 6 a f)) f
  | .aaa => plus a (lowDigitStep 0x106 a f) f
  | .aad => plus (a.slice 0 8) (a.field 8 8 * b.toNat) f
  | .aad => plus (a.slice 0 8) (a.field 8 8 * b.toNat) f
  | .aas => lowDigitFlags (a - Bits.ofNat n (lowDigitStep 6 a f)) f
  | .aas => minus a (lowDigitStep 0x106 a f) f
  | .badDecimal => rounded (Extended.ofDecimal (Bits.ofNat 80 (x 0)))
  | .bextr => { resultFlags a f with af := true, sf := false }
  | .bf16ScaleKeepsNan | .bf8SparesInfinity | .hf8SparesInfinity | .biasesAdjacent
  | .biasSkipsDenormal => none
  | .blsi | .blsmsk | .blsr | .andn | .bzhi => resultFlags a (cleared f)
  | .bsf => if scanKeeps then f else scanFlags .low a f
  | .bsf => scanFlags .low a f
  | .bsr => if scanKeeps then f else scanFlags .high a f
  | .bsr => scanFlags .high a f
  | .bswap16 => some 0
  | .bzhi | .aaa | .aas | .daa | .das | .aam | .aad | .controlMove | .modeChange | .rolImm
  | .daa => plus a (digitsStep a f) f
  | .das => minus a (digitsStep a f) f
  | .div | .idiv => { f with pf := false, af := true, zf := false, sf := false }
  | .div | .idiv | .bitTest | .rolImm | .rorImm | .controlMove | .modeChange => f
  | .dotNan => dotNan width (x 0) fun i => x (i + 1)
  | .extrq => some ((Bits.ofNat 64 (x 0)).field (x 3) (fieldWidth (x 2)))
  | .failedRandom | .realVerw => none
  | .insertq =>
  | .leafBeyond =>
  | .log2 | .log2p1 | .pairedSin | .pairedCos
  | .logic | .mul | .imul | .div | .idiv | .shl | .shr | .sar | .rol | .ror | .rcl | .rcr | .shld
  | .longShld => some (longShiftOn chip .left (x 0) (x 1) (x 2))
  | .longShrd => some (longShiftOn chip .right (x 0) (x 1) (x 2))
  | .looseFunctions => some 0
  | .mul | .imul => { resultFlags (a * b) f with zf := false, af := false }
  | .mul | .imul | .bitTest => f
  | .number v _ => some (Extended.round X87.initial.control [] (Ieee.exactly v)).value.toNat
  | .rcl => if k % (n + 1) == 0 then f else { f with of := top a 0 != top a 1 }
  | .rcl => { f with of := top b 0 != (Direction.left.rotateWithCarry f.cf a k).msb }
  | .rcp | .rsqrt | .rcp14 | .rsqrt14 | .rcpBf16 | .rsqrtBf16 | .sin | .cos | .tan | .atan | .exp2m1
  | .rcr => if k % (n + 1) == 0 then f else { f with of := top a 0 != f.cf }
  | .remainderStep => some (x 0 % 32)
  | .rol => { f with of := top a 0 != top a 1 }
  | .rol | .rolImm => { f with of := top b 0 != b.bit 0 }
  | .ror => { f with of := top a 0 != a.bit 0 }
  | .rorImm => some (flags chip x u).toBits.toNat
  | .shl => { f with cf := k == n && a.bit 0, af := false, of := top a 0 != top a 1 }
  | .shl | .shld =>
  | .shld =>
  | .shr => { f with cf := k == n && top a 0, af := false, of := top a 0 }
  | .shr | .sar | .ror | .rorImm | .rcr => { f with af := true, of := top b 0 != top b 1 }
  | .shrd =>
  | .shrd =>
  | .shrd | .bitTest | .bsf | .bsr | .tzcnt | .lzcnt | .blsi | .blsmsk | .blsr | .andn | .bextr
  | .tileSumKeepsDenormal | .bf16FlushesEarly | .bf16DenormalScaled | .bf16InfinityInvalid
  | .tzcnt | .lzcnt => { cleared f with of := f.of }
  | _ => cleared f
  | _ => cleared f
  | _ => none
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The results that the manuals leave undefined, as each chip computes them. -/
/-- A 16-bit shift by more than 16 goes on from the fill into `next`. -/
/-- Bit `i` counted from the top. -/
/-- Intel continues with the destination, AMD with the fill. -/
/-- OF comes from the first step of a shift. After a shift `b` is the result, or the fill if the
/-- OF comes from the last step of a shift. A double shift takes CF, and SHLD also OF, from the
/-- The first NaN in the order Intel adds. Of four lanes: the partner, the lane, their sum, then
/-- The inputs are the old flags, the width, two operands and a count. -/
/-- The number as FBLD loads it. A bad digit counts with its binary value. -/
/-- The result, given input number `i` as `x i`, in the order that the instruction lists them. -/
@[expose] public section
count `k` exceeds the width. -/
def amdFlags (scanKeeps : Bool) (f : Flags) (a b : Bits n) (k : Nat) : ChipResult → Flags
def Chip.undefinedResult (chip : Chip) (width : Nat) (x : Nat → Nat) (u : ChipResult) :
def cleared (f : Flags) : Flags := { Flags.ofBits 0#64 with df := f.df }
def digitsStep (a : Bits n) (f : Flags) : Nat :=
def dotNan (width lane : Nat) (term : Nat → Nat) : Option Nat :=
def fieldWidth (length : Nat) : Nat := if length == 0 then 64 else length
def flags (chip : Chip) (x : Nat → Nat) (u : ChipResult) : Flags :=
def intelFlags (f : Flags) (a b : Bits n) (k : Nat) : ChipResult → Flags
def longShift (direction : Direction) (fill next : Bits n) (k : Nat) : Bits n :=
def longShiftOn (chip : Chip) (direction : Direction) (a fill k : Nat) : Nat :=
def lowDigitFlags (x : Bits n) (f : Flags) : Flags := resultFlags (x &&& 15#n) (cleared f)
def lowDigitStep (step : Nat) (a : Bits n) (f : Flags) : Nat :=
def minus (a : Bits n) (k : Nat) : Flags → Flags := subFlags a (Bits.ofNat n k) (a - Bits.ofNat n k)
def plus (a : Bits n) (k : Nat) : Flags → Flags := addFlags a (Bits.ofNat n k) (a + Bits.ofNat n k)
def rounded : X87Value → Option Nat
def scanFlags (start : Half) (x : Bits n) (f : Flags) : Flags :=
def top (x : Bits n) (i : Nat) : Bool := x.bit (n - 1 - i)
end Results
end X86
module
namespace Results
namespace X86
open Insn
open Results
public import X86.Arith.Extended
public import X86.Arith.Scalar
public import X86.Chip.Chip
shift without the fill. -/
the same in the other pair. Of two: the lane, the partner, their sum. -/
variable {n : Nat}
