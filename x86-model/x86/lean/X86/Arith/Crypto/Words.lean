















    Bits n :=
    c := cdgh.lane w 3, d := cdgh.lane w 2, g := cdgh.lane w 1, h := cdgh.lane w 0 }
  (a b c d e f g h : Bits w)
  (List.range (n / w)).foldl (fun x i => Bits.slice (next x (inputs.lane w i) ++ x) w n) window
  xorAll (ks.map fun k => rotateLeft k x)
  xorAll (ks.map fun k => rotateRight k x)
  { a := abef.lane w 3, b := abef.lane w 2, e := abef.lane w 1, f := abef.lane w 0
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Word operations that several ciphers and hashes share. -/
/-- Each register holds four variables, the first in the highest lane. -/
/-- The bits of `y` where `x` is set and of `z` elsewhere. -/
/-- The next terms of a recurrence, one per lane of `inputs`. A window holds the latest terms,
/-- The working variables of SHA-2 and SM3. -/
@[expose] public section
def HashState.abef (s : HashState w) : Bits (4 * w) := Bits.ofList (4 * w) [s.f, s.e, s.b, s.a]
def HashState.ofRegisters (w : Nat) (abef cdgh : Bits (4 * w)) : HashState w :=
def majority (x y z : Bits n) : Bits n := (x &&& y) ||| (x &&& z) ||| (y &&& z)
def recurrence (next : (window : Bits n) → (input : Bits w) → Bits w) (window inputs : Bits n) :
def rotateLeft (k : Nat) (x : Bits n) : Bits n := ShiftOp.apply x k .rol
def rotateRight (k : Nat) (x : Bits n) : Bits n := ShiftOp.apply x k .ror
def selectBits (x y z : Bits n) : Bits n := (x &&& y) ||| (~~~x &&& z)
def xorAll (xs : List (Bits n)) : Bits n := xs.foldl (fun x y => x ^^^ y) 0#n
def xorLeftRotations (ks : List Nat) (x : Bits n) : Bits n :=
def xorRightRotations (ks : List Nat) (x : Bits n) : Bits n :=
end X86.Insn
module
namespace X86.Insn
oldest in the lowest lane. -/
public import X86.Arith.Scalar
structure HashState (w : Nat) where
variable {n w : Nat}
