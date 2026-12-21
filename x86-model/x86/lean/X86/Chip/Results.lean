-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Chip.Chip
public import X86.Arith.Scalar
public import X86.Arith.Extended

/-! The results that the manuals leave undefined, as each chip computes them. -/

@[expose] public section
namespace X86
open Insn
namespace Results
variable {n : Nat}

def cleared (f : Flags) : Flags := { Flags.ofBits 0#64 with df := f.df }

/-- Bit `i` counted from the top. -/
def top (x : Bits n) (i : Nat) : Bool := x.bit (n - 1 - i)

/-- A 16-bit shift by more than 16 goes on from the fill into `next`. -/
def longShift (direction : Direction) (fill next : Bits n) (k : Nat) : Bits n :=
  direction.shiftIn fill next (k - n)

def scanFlags (start : Half) (x : Bits n) (f : Flags) : Flags :=
  let index := Bits.ofNat 8 (if x.toNat == 0 then 0 else start.firstSet x)
  { cleared f with pf := (resultFlags index f).pf }

def lowDigitStep (step : Nat) (a : Bits n) (f : Flags) : Nat :=
  if 9 <ᵇ a.field 0 4 || f.af then step else 0

def digitsStep (a : Bits n) (f : Flags) : Nat :=
  lowDigitStep 6 a f + (if 0x99 <ᵇ a.toNat || f.cf then 0x60 else 0)

def plus (a : Bits n) (k : Nat) : Flags → Flags := addFlags a (Bits.ofNat n k) (a + Bits.ofNat n k)

def minus (a : Bits n) (k : Nat) : Flags → Flags := subFlags a (Bits.ofNat n k) (a - Bits.ofNat n k)

def lowDigitFlags (x : Bits n) (f : Flags) : Flags := resultFlags (x &&& 15#n) (cleared f)

/-- OF comes from the first step of a shift. After a shift `b` is the result, or the fill if the
count `k` exceeds the width. -/
def intelFlags (f : Flags) (a b : Bits n) (k : Nat) : ChipResult → Flags
  | .mul | .imul => { resultFlags (a * b) f with zf := false, af := false }
  | .div | .idiv | .bitTest | .rolImm | .rorImm | .controlMove | .modeChange => f
  | .shl => { f with cf := k == n && a.bit 0, af := false, of := top a 0 != top a 1 }
  | .shr => { f with cf := k == n && top a 0, af := false, of := top a 0 }
  | .rol => { f with of := top a 0 != top a 1 }
  | .ror => { f with of := top a 0 != a.bit 0 }
  | .rcl => if k % (n + 1) == 0 then f else { f with of := top a 0 != top a 1 }
  | .rcr => if k % (n + 1) == 0 then f else { f with of := top a 0 != f.cf }
  | .shld =>
    { resultFlags (longShift .left b a k) f with
      cf := b.bit (2 * n - k), af := false, of := top a 0 != top a 1 }
  | .shrd =>
    { resultFlags (longShift .right b a k) f with
      cf := b.bit (k - n - 1), af := false, of := top a 0 != b.bit (n - k) }
  | .bsf => scanFlags .low a f
  | .bsr => scanFlags .high a f
  | .aaa => lowDigitFlags (a + Bits.ofNat n (lowDigitStep 6 a f)) f
  | .aas => lowDigitFlags (a - Bits.ofNat n (lowDigitStep 6 a f)) f
  | .aad => plus (a.slice 0 8) (a.field 8 8 * b.toNat) f
  | _ => cleared f

/-- OF comes from the last step of a shift. A double shift takes CF, and SHLD also OF, from the
shift without the fill. -/
def amdFlags (scanKeeps : Bool) (f : Flags) (a b : Bits n) (k : Nat) : ChipResult → Flags
  | .mul | .imul | .bitTest => f
  | .div | .idiv => { f with pf := false, af := true, zf := false, sf := false }
  | .shl | .shld =>
    { resultFlags (longShift .left b b k) f with
      cf := false, af := true, of := k ≤ᵇ n && (k <ᵇ n && top a k) != top a (k - 1) }
  | .shr | .sar | .ror | .rorImm | .rcr => { f with af := true, of := top b 0 != top b 1 }
  | .shrd =>
