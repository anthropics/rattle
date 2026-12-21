



























    ((x.add (minus 1 0)).divFit (x.addFit (plus 1 0)))
    arctan := arctan, roundAngle := Ratio.fit, f2xm1 := f2xm1, log2 := log2, log2p1 := log2p1
    cosineSetsC1 := false }
   (plus 1 0).add ((polynomial cosTerms z).mulFit z))
   minus 0x9978EFFE48A95AC2F 59, plus 1 0]
   minus 0xAFA1F16E6FB500D11 63, plus 0xB6A503B056EB13DB4 73]
   minus 0xC9C9E8AD0844C0A86 104, plus 0xD5845179857FB92D8 112]
   minus 0xD4B6AE36D5B8E3600 58, minus 0xDA6E56E03810DB7BC 60, minus 0xC4D3AF2F7FA83CDCF 63,
   minus 0xD515D5CADD2BE6851 68]
   minus 0xD5512389E29266918 108]
   minus 0xE0AFBDE8C5AE3F30D 68, minus 0xA2C53DD69DB54520A 78]
   minus 0xE5930247822CDFEB4 64, plus 1 0]
   plus 0x8AD3B33EB2B2E3522 62, plus 1 0]
   plus 0xA2C4E11DF337A7260 55, plus 0xF6D6F58F5D554D666 57, plus 0xC1EE831D4E1EF4356 59,
   plus 0xB8EF1D299845C8FA5 86, minus 0xD7322946BF340562F 93, plus 0xB0904623E70848EF5 100,
   plus 0xCA971A0EC1C941403 74]
   plus 0xD00D00D00CABFC913 83, minus 0x93F27DBB3E4B5C30A 89, plus 0x8F76C6975F788B746 96,
   plus 1 0]
  ((c.mulFit z).mulFit (polynomial top z)).divFit (polynomial bottom z)
  ((polynomial tanTop z).mulFit x, polynomial tanBottom z)
  (a.add a).div ((polynomial expBottom z).addFit (a.flip true))
  (whole.addFit c).addFit (tail logTop logBottom c u)
  (x.add ((x.mulFit z).mulFit (polynomial sinTerms z)),
  [minus 0xAAAAAAAAAAAAAA973 70, plus 0x8888888888885699C 74, minus 0xD00D00D00C5365144 80,
  [minus 0xFB86924C075D91FF3 59, minus 0xB64FBEB43CAEC8D47 57, minus 0xC99C37596F7BF0482 57,
  [minus 1 1, plus 0xAAAAAAAAAAAAAAA48 72, minus 0xB60B60B60B609BCA3 77,
  [plus 0x91D2E11354BED126E 62, minus 0x9BB9DBE5AC1390104 61, plus 0xDC76107462B92F7D5 62,
  [plus 0xAA2FA223AD82D2D2D 46, plus 0x96F2C97DDDF7901AF 50, plus 0xEA5C0005E3C9B59AA 58,
  [plus 0xB9F25A5EEF7C79A2C 48, minus 0xAF0574AC9E2788B64 49, plus 0xA36F5651E07EE2670 53,
  [plus 0xB9F25A5EEF7C79A2C 48, minus 0xCC3A370AA4A789270 51, plus 0xBAE23C0C0DF90B4E9 56,
  [plus 0xBCA4EDB905862D89D 57, plus 0xA507BF7C87F0CF2C9 55, plus 0xE603918FEA128E022 55,
  [plus 0xC26E816F1BA9169FC 64, minus 0x954E207FD49A50EC0 63, plus 0x801D4F197E47378A3 64,
  [plus 0xEBED907FCBB85B9D8 48, plus 0xE87D6BDA437AFE244 54, plus 0x9BE60D47A553A74BD 62,
  if 4 * u.size <ᵇ u.bottom then logRatio (plus 0 0) u else log2 (x.addFit (plus 1 0))
  let a := (polynomial expTop z).mulFit x
  let c := u.mulFit (signed false (2 * Series.unit) Series.ln2).fit
  let places := (Nat.log2 (v.size * v.size) + 1) / 2
  let u := (signed false low high).fit
  let u := x.divFit (x.addFit (plus 2 0))
  let x := plus v.size places
  let z := u.mulFit u
  let z := x.mulFit x
  let z := x.mulFit x
  let z := x.mulFit x
  logRatio ((plus places 0).add (minus (Nat.log2 v.bottom) 0))
  terms.foldr (fun c p => (p.mulFit z).addFit c) (plus 0 0)
  u.add (tail arctanTop arctanBottom u u)
  { sinCos := sinCos, pairedSinCos := sinCos, tanParts := tanParts
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The x87 functions of AMD's chips, fitted to their outputs: polynomials and quotients of
/-- `c * z` times a quotient of polynomials in `z = u ^ 2`. -/
/-- `whole + log2 ((1 + u) / (1 - u))`. -/
/-- The operand is first scaled to lie between `√2 / 2` and `√2`. -/
@[expose] public section
def addFit (x y : Ratio) : Ratio := (x.add y).fit
def all : X87Functions :=
def arctan (low high : Nat) : Ratio :=
def arctanBottom : List Ratio :=
def arctanTop : List Ratio :=
def cosTerms : List Ratio :=
def divFit (x y : Ratio) : Ratio := (x.div y).fit
def expBottom : List Ratio :=
def expTop : List Ratio :=
def f2xm1 (x : Ratio) : Ratio :=
def fit (x : Ratio) : Ratio := x.round .nearest 68
def log2 (v : Ratio) : Ratio :=
def log2p1 (x : Ratio) : Ratio :=
def logBottom : List Ratio :=
def logRatio (whole u : Ratio) : Ratio :=
def logTop : List Ratio :=
def mulFit (x y : Ratio) : Ratio := (x.mul y).fit
def polynomial (terms : List Ratio) (z : Ratio) : Ratio :=
def sinCos (x : Ratio) : Ratio × Ratio :=
def sinTerms : List Ratio :=
def tail (top bottom : List Ratio) (c u : Ratio) : Ratio :=
def tanBottom : List Ratio :=
def tanParts (x : Ratio) : Ratio × Ratio :=
def tanTop : List Ratio :=
end AmdFunctions
end Ratio
end X86
module
namespace AmdFunctions
namespace Ratio
namespace X86
open Insn
open Ratio (signed plus minus)
polynomials, in which most steps round to 68 bits. -/
public import X86.Chip.X87Functions
