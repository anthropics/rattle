-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Chip.X87Functions

/-! The x87 functions of AMD's chips, fitted to their outputs: polynomials and quotients of
polynomials, in which most steps round to 68 bits. -/

@[expose] public section
namespace X86
open Insn

namespace Ratio

def fit (x : Ratio) : Ratio := x.round .nearest 68
def addFit (x y : Ratio) : Ratio := (x.add y).fit
def mulFit (x y : Ratio) : Ratio := (x.mul y).fit
def divFit (x y : Ratio) : Ratio := (x.div y).fit

end Ratio

namespace AmdFunctions
open Ratio (signed plus minus)

def sinTerms : List Ratio :=
  [minus 0xAAAAAAAAAAAAAA973 70, plus 0x8888888888885699C 74, minus 0xD00D00D00C5365144 80,
   plus 0xB8EF1D299845C8FA5 86, minus 0xD7322946BF340562F 93, plus 0xB0904623E70848EF5 100,
   minus 0xD5512389E29266918 108]

def cosTerms : List Ratio :=
  [minus 1 1, plus 0xAAAAAAAAAAAAAAA48 72, minus 0xB60B60B60B609BCA3 77,
   plus 0xD00D00D00CABFC913 83, minus 0x93F27DBB3E4B5C30A 89, plus 0x8F76C6975F788B746 96,
   minus 0xC9C9E8AD0844C0A86 104, plus 0xD5845179857FB92D8 112]

def tanTop : List Ratio :=
  [plus 0xB9F25A5EEF7C79A2C 48, minus 0xCC3A370AA4A789270 51, plus 0xBAE23C0C0DF90B4E9 56,
   minus 0xAFA1F16E6FB500D11 63, plus 0xB6A503B056EB13DB4 73]

def tanBottom : List Ratio :=
  [plus 0xB9F25A5EEF7C79A2C 48, minus 0xAF0574AC9E2788B64 49, plus 0xA36F5651E07EE2670 53,
   minus 0x9978EFFE48A95AC2F 59, plus 1 0]

def expTop : List Ratio :=
  [plus 0xEBED907FCBB85B9D8 48, plus 0xE87D6BDA437AFE244 54, plus 0x9BE60D47A553A74BD 62,
   plus 0xCA971A0EC1C941403 74]

def expBottom : List Ratio :=
  [plus 0xAA2FA223AD82D2D2D 46, plus 0x96F2C97DDDF7901AF 50, plus 0xEA5C0005E3C9B59AA 58,
   plus 1 0]

def arctanTop : List Ratio :=
  [minus 0xFB86924C075D91FF3 59, minus 0xB64FBEB43CAEC8D47 57, minus 0xC99C37596F7BF0482 57,
   minus 0xD4B6AE36D5B8E3600 58, minus 0xDA6E56E03810DB7BC 60, minus 0xC4D3AF2F7FA83CDCF 63,
   minus 0xE0AFBDE8C5AE3F30D 68, minus 0xA2C53DD69DB54520A 78]

def arctanBottom : List Ratio :=
  [plus 0xBCA4EDB905862D89D 57, plus 0xA507BF7C87F0CF2C9 55, plus 0xE603918FEA128E022 55,
   plus 0xA2C4E11DF337A7260 55, plus 0xF6D6F58F5D554D666 57, plus 0xC1EE831D4E1EF4356 59,
