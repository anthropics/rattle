











































    (moved sine cosine, moved cosine (sine.flip true))
    (x.add (x.mulLong (series z sinTerms).short), (plus 1 0).add (series z cosTerms).long)
    arctan := arctan, roundAngle := Ratio.long, f2xm1 := f2xm1, log2 := log2, log2p1 := log2p1
    cosineSetsC1 := true }
    known.add ((known.addShort (plus 1 0)).mulLong rest)
    let cosine := (taylor 1 (x.centre 2)).stored
    let even := z.mulLong (whole z (odds expTerms)).short
    let known := (trueF2xm1 (x.centre 4)).stored
    let moved := fun (a b : Ratio) => a.add ((a.mulLong q).addLong (b.mulLong p))
    let odd := (whole z (odds expRest)).long.mulLong u
    let odd := u.mulLong (whole z (evens expTerms)).short
    let p := r.addShort ((whole z sinRest).long.mulLong r)
    let q := (whole z cosRest).short
    let r := x.sub (x.centre 2)
    let rest := (u.addShort (whole z (evens expRest)).long).addShort odd
    let sine := ((x.centre 2).mul (taylor 2 (x.centre 2))).stored
    let u := ln2.mulLong x
    let u := ln2.mulShort (x.sub (x.centre 4))
    let z := r.mulLong r
    let z := u.mulLong (ln2.mulShort x)
    let z := u.mulLong u
    let z := x.mulLong x
    Series.unit
    u.add ((z.mul (plus 1 1)).addShort (odd.addShort even))
   plus 0x8888888884A19DA18 74, plus 0xB60B87BA72039D4A0 77, plus 0xD00D311271E9E4630 80]
   plus 0x8F8B6D2BA1A251350 96]
   plus 0xB60B60B60B5FA85E8 77, plus 0xD00D00D02C7688328 80, plus 0xD00D00D02BA36DB14 83,
   plus 0xB8EAE2DCC1E642480 86]
   plus 0xB8EF1B1C07098E756 86, plus 0x93F27C1DE83AC10D6 89, plus 0xD7516CB681F3819D0 93,
   plus 0xB8EF1D29EA12ADAE0 86, minus 0xD7322245DF40A65E0 93, plus 0xB0607E04C29ABC9B0 100]
   plus 0xC20114D2C4F925F72 83, plus 0x9883CD9DA50F448D0 86, plus 0xFB5BA9D4787FDCC40 90]
   plus 0xD007311AADC77FE20 83]
   plus 0xD00D00CEB6AB3E59E 83, minus 0x93F275EC3EA692600 89, plus 0x8F49E4906A29835F0 96]
   plus 0xE3707E826711365E0 71]
   plus 0xE38E3897CDECC5922 71, minus 0xBA2DC17BC1625DDD0 71, plus 0x9C8077C7C78E4B540 71]
  (exponent.add high).addLong (rest.addLong (known.sub high).stored)
  (List.range ((terms.length + 1) / 2)).map fun i => terms.getD (2 * i) (plus 0 0)
  (parts.1.long, parts.2.long)
  (terms.getD 0 (plus 0 0)).addLong (z.mulLong (polynomial z (terms.drop 1)))
  (z.mulLong (polynomial w (evens terms))).add (whole w (odds terms)).long
  [minus 0xAAAAAAAAAAAAA6BE0 69, plus 0xCCCCCCCCC8411602C 70, minus 0x924923C0CA7586F70 70,
  [minus 0xAAAAAAAAAAAAAA88A 70, plus 0x8888888888747FB6C 74, minus 0xD00D00C164089D35C 80,
  [minus 0xAAAAAAAAAAAAAAA86 69, plus 0xCCCCCCCCCCCC2D6E6 70, minus 0x9249249241F948926 70,
  [minus 0xAAAAAAAAAAAAAAAAA 70, plus 0x88888888888887C6A 74, minus 0xD00D00D00CEE78EE8 80,
  [minus 0xFFFFFFFFFFFFFF450 69, plus 0xAAAAAAAAAA739F5CC 72, minus 0xB60B60A1E6365CE26 77,
  [minus 0xFFFFFFFFFFFFFFFFC 69, plus 0xAAAAAAAAAAAAA84EE 72, minus 0xB60B60B60B4314374 77,
  [plus 0xA3FE9FFD641DA2E92 72, plus 0xBD19A0FD6304E8694 76, plus 0x81CA80C364DBADB84 79,
  [plus 0xAAAAAAAAAAAAAAB1C 70, plus 0xAAAAAAAAAAAAAAB16 72, plus 0x888888888887B6C42 74,
  [plus 0xF6384EE1D0250F822 68, plus 0x93BB6280C94BA617A 68, plus 0xD310F370F269E25C0 69]
  [plus 1 1, plus 0xAAAAAAAAAAAAAB09E 70, plus 0xAAAAAAAAA72FFFFA8 72,
  else
  else if j <ᵇ 2 then arctanNear arctanTerms longPolynomial u
  else if x.below 0 then
  else if x.below 2 then
  else if x.below 2 then
  else known.add (arctanNear arctanRest polynomial rest).long
  else trueF2xm1 x
  if (v.add (minus 1 0)).below 3 then logNearOne (v.add (minus 1 0)) else logElsewhere v
  if u.below 40 then u
  if x.below 3 then logNearOne x else logElsewhere (x.addLong (plus 1 0))
  if x.below 68 then (x, plus 1 0)
  if x.below 68 then ln2.mul x
  let c := x.centre 5
  let exponent := (plus (Nat.log2 v.size) 0).add (minus (Nat.log2 v.bottom) 0)
  let high := known.round .nearest 40
  let j := (64 * low + high - 1) / (2 * high)
  let known := (ofExact (Series.angle false false 32 j)).stored
  let known := ofExact (Series.timesLog2 (.finite false one) c.size c.bottom)
  let p := (longPolynomial w (evens terms)).addShort ((oddHalf w (odds terms)).mulLong z)
  let parts := sinCos whole x
  let rest := (top.div (plus (32 * high + j * low) 0).long).long
  let rest := (twoOverLn2.mulLong u).addShort ((whole (u.mulLong u) logRest).long.mulLong u)
  let square := c.size * c.size * Series.unit / (c.bottom * c.bottom)
  let top := (plus (32 * low) 0).add (minus (j * high) 0)
  let u := ((twoOverLn2.mulLong x).div (x.addLong (plus 2 0))).long
  let u := ((x.sub c).div (x.addShort c)).short
  let u := (signed false low high).long
  let w := z.mulLong z
  let w := z.mulLong z
  let width := 2 ^ (Nat.log2 x.size - bits)
  let x := plus v.size (Nat.log2 v.size)
  let z := u.mulShort u
  ofExact (Series.f2xm1 (.finite x.negative (x.size * one / x.bottom)))
  signed false (Series.sum true square (fun _ => 1) fun i => (2 * i + k) * (2 * i + k + 1))
  signed x.negative ((2 * (x.size / width) + 1) * width) (2 * x.bottom)
  u.add ((u.mulLong z).mulLong p)
  u.addLong (u.mulLong (halves (u.mulShort u) logTerms).short)
  { sinCos := sinCos halves, pairedSinCos := sinCos whole, tanParts := tanParts
  | .ratio s a b => signed s a (b * one)
  | [] => plus 0 0
  | _ => plus 0 0
  | c :: rest => if rest.isEmpty then c else c.addShort (z.mulLong (polynomial z rest))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The x87 functions of Intel's chips, fitted to their outputs. A small operand goes into a
/-- `z` times the polynomial. -/
/-- A constant as the chip holds it. -/
/-- A product uses 64 bits of its second factor. -/
/-- The cosine of `c` for `k = 1`, and its sine over `c` for `k = 2`. -/
/-- The known logarithm is kept in two parts, the first of 40 bits. -/
/-- The known points are the multiples of `1 / 32`. A tie takes the lower one. -/
/-- The magnitude is below `2 ^ -places`. -/
/-- The middle of the numbers that share `bits` bits after the leading one with `x`, which is
/-- The same, as two polynomials in `z ^ 2`. -/
/-- The same, but the sum with the first term is long. -/
@[expose] public section
a result of `round`. -/
def addLong (x y : Ratio) : Ratio := (x.add y).long
def addShort (x y : Ratio) : Ratio := (x.add y).short
def all : X87Functions :=
def arctan (low high : Nat) : Ratio :=
def arctanNear (terms : List Ratio) (oddHalf : Ratio → List Ratio → Ratio) (u : Ratio) : Ratio :=
def arctanRest : List Ratio :=
def arctanTerms : List Ratio :=
def below (x : Ratio) (places : Nat) : Bool := 2 ^ places * x.size <ᵇ x.bottom
def centre (x : Ratio) (bits : Nat) : Ratio :=
def cosRest : List Ratio :=
def cosTerms : List Ratio :=
def evens (terms : List Ratio) : List Ratio :=
def expRest : List Ratio :=
def expTerms : List Ratio :=
def f2xm1 (x : Ratio) : Ratio :=
def halves (z : Ratio) (terms : List Ratio) : Ratio :=
def ln2 : Ratio := (signed false Series.ln2 Series.unit).stored
def log2 (v : Ratio) : Ratio :=
def log2p1 (x : Ratio) : Ratio :=
def logElsewhere (v : Ratio) : Ratio :=
def logNearOne (x : Ratio) : Ratio :=
def logRest : List Ratio :=
def logTerms : List Ratio :=
def long (x : Ratio) : Ratio := x.round .towardZero 67
def longPolynomial (z : Ratio) (terms : List Ratio) : Ratio :=
def mulLong (x y : Ratio) : Ratio := (x.times y).long
def mulShort (x y : Ratio) : Ratio := (x.times y).short
def odds (terms : List Ratio) : List Ratio := evens (terms.drop 1)
def ofExact : ExactResult → Ratio
def polynomial (z : Ratio) : List Ratio → Ratio
def short (x : Ratio) : Ratio := x.round .nearest 64
def sinCos (series : Ratio → List Ratio → Ratio) (x : Ratio) : Ratio × Ratio :=
def sinRest : List Ratio :=
def sinTerms : List Ratio :=
def stored (x : Ratio) : Ratio := x.round .nearest 67
def tanParts (x : Ratio) : Ratio × Ratio :=
def taylor (k : Nat) (c : Ratio) : Ratio :=
def times (x y : Ratio) : Ratio := x.mul (y.round .towardZero 64)
def trueF2xm1 (x : Ratio) : Ratio :=
def twoOverLn2 : Ratio := (signed false (2 * Series.unit) Series.ln2).stored
def whole (z : Ratio) (terms : List Ratio) : Ratio := z.times (polynomial z terms)
end IntelFunctions
end Ratio
end X86
module
namespace IntelFunctions
namespace Ratio
namespace X86
open Extended (one)
open Insn
open Ratio (signed plus minus ofExact)
polynomial. Otherwise the function is known at a nearby point, and a shorter polynomial covers the
public import X86.Chip.X87Functions
rest. Most steps cut their result to 67 bits (`long`) or round it to 64 (`short`). -/
