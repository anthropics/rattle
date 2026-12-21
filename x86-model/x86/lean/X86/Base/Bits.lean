-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Prelude

@[expose] public section
namespace X86

/-- An `n`-bit word. The model uses the functions below, negation, literals such as `5#64`, and
`+ - * / % &&& ||| ^^^ ~~~ <<< >>> ++ == !=`. -/
abbrev Bits (n : Nat) := BitVec n

abbrev Byte := Bits 8

namespace Bits
variable {n m : Nat}

abbrev toNat (x : Bits n) : Nat := BitVec.toNat x

abbrev ofNat (n v : Nat) : Bits n := BitVec.ofNat n v

def ofBool (n : Nat) (b : Bool) : Bits n := ofNat n (if b then 1 else 0)

def allOnes (n : Nat) : Bits n := BitVec.allOnes n

def bit (x : Bits n) (i : Nat) : Bool := BitVec.getLsbD x i

def msb (x : Bits n) : Bool := bit x (n - 1)

/-- The two's-complement value. -/
def toInt (x : Bits n) : Int := BitVec.toInt x

def ofInt (n : Nat) (v : Int) : Bits n := BitVec.ofInt n v

def ult (x y : Bits n) : Bool := toNat x <ᵇ toNat y

def ule (x y : Bits n) : Bool := toNat x ≤ᵇ toNat y

def slt (x y : Bits n) : Bool := toInt x <ᵇ toInt y

def sle (x y : Bits n) : Bool := toInt x ≤ᵇ toInt y

/-- Shift right, filling with the sign bit. -/
def sshiftRight (x : Bits n) (k : Nat) : Bits n := BitVec.sshiftRight x k

/-- Zero-extend or truncate. -/
