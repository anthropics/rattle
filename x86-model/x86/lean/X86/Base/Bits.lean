


































  List.foldl (fun x p => setBit x p.1 p.2) (0#n) bits
  ofFlags n ((onePositions mask).zipIdx.map fun p => (p.1, x.bit p.2))
  ofNat n (List.foldr (fun x v => toNat x + 2 ^ w * v) 0 xs)
  x ^^^ (zext n (slice x lo m ^^^ y) <<< lo)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-- `x` with `y` written at bit `lo`. -/
/-- An `n`-bit word. The model uses the functions below, negation, literals such as `5#64`, and
/-- Element `i` of `x`, seen as a vector of `w`-bit elements. -/
/-- Little-endian bytes. -/
/-- Move the low bits of `x` to the positions set in `mask`. -/
/-- Shift right, filling with the sign bit. -/
/-- Sign-extend or truncate. -/
/-- The `len` bits of `x` starting at bit `lo`. -/
/-- The two's-complement value. -/
/-- The word whose `w`-bit elements are `xs`, lowest first. -/
/-- The word with the listed bits, and zero elsewhere. -/
/-- Zero-extend or truncate. -/
@[expose] public section
`+ - * / % &&& ||| ^^^ ~~~ <<< >>> ++ == !=`. -/
abbrev Bits (n : Nat) := BitVec n
abbrev Byte := Bits 8
abbrev ofNat (n v : Nat) : Bits n := BitVec.ofNat n v
abbrev toNat (x : Bits n) : Nat := BitVec.toNat x
def allOnes (n : Nat) : Bits n := BitVec.allOnes n
def bit (x : Bits n) (i : Nat) : Bool := BitVec.getLsbD x i
def field (x : Bits n) (lo len : Nat) : Nat := toNat (slice x lo len)
def lane (x : Bits n) (w i : Nat) : Bits w := slice x (w * i) w
def msb (x : Bits n) : Bool := bit x (n - 1)
def ofBool (n : Nat) (b : Bool) : Bits n := ofNat n (if b then 1 else 0)
def ofBytes (n : Nat) (bs : List Byte) : Bits n := ofList n bs
def ofFlags (n : Nat) (bits : List (Nat × Bool)) : Bits n :=
def ofInt (n : Nat) (v : Int) : Bits n := BitVec.ofInt n v
def ofLanes (n w : Nat) (f : Nat → Bits w) : Bits n := ofList n (List.map f (List.range (n / w)))
def ofList (n : Nat) {w : Nat} (xs : List (Bits w)) : Bits n :=
def onePositions (x : Bits n) : List Nat := (List.range n).filter (bit x)
def pdep (x mask : Bits n) : Bits n :=
def pext (x mask : Bits n) : Bits n := ofList n ((onePositions mask).map (x.lane 1))
def setBit (x : Bits n) (i : Nat) (b : Bool) : Bits n := splice x i (ofBool 1 b)
def sext (m : Nat) (x : Bits n) : Bits m := BitVec.signExtend m x
def sle (x y : Bits n) : Bool := toInt x ≤ᵇ toInt y
def slice (x : Bits n) (lo len : Nat) : Bits len := zext len (x >>> lo)
def slt (x y : Bits n) : Bool := toInt x <ᵇ toInt y
def splice (x : Bits n) (lo : Nat) (y : Bits m) : Bits n :=
def sshiftRight (x : Bits n) (k : Nat) : Bits n := BitVec.sshiftRight x k
def subsetOf (x y : Bits 64) : Bool := x &&& ~~~y == 0#64
def toBytes (x : Bits n) : List Byte := List.map (lane x 8) (List.range (n / 8))
def toInt (x : Bits n) : Int := BitVec.toInt x
def ule (x y : Bits n) : Bool := toNat x ≤ᵇ toNat y
def ult (x y : Bits n) : Bool := toNat x <ᵇ toNat y
def zext (m : Nat) (x : Bits n) : Bits m := BitVec.setWidth m x
end Bits
end X86
module
namespace Bits
namespace X86
public import X86.Base.Prelude
variable {n m : Nat}
