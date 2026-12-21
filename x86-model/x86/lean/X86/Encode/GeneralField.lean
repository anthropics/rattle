

















    let flags := 8 * flag g.of + 4 * flag g.sf + 2 * flag g.zf + flag g.cf
    { inVvvv (.plain (31 - (16 * (code / 8) + flags))) with mask := some (Bits.ofNat 3 code) }
  match sourceCode g.cond with
  { join [vvvvGpr first, rmGpr second, require (first != .rsp && second != .rsp)] with nd := true }
  | .always => some 10
  | .b16 => forms .b16
  | .b32 => forms .b32
  | .b64 => forms .b64
  | .b8 => []
  | .cond .parityEven | .cond .parityOdd => none
  | .cond c => some (condCode c)
  | .counted => rep .rep
  | .cs => inReg (.plain 1)
  | .ds => inReg (.plain 3)
  | .ds => segReg .ds
  | .es => inReg (.plain 0)
  | .es => segReg .es
  | .fs => inReg (.plain 4)
  | .fs => segReg .fs
  | .gs => inReg (.plain 5)
  | .gs => segReg .gs
  | .imm selector offset => join [unsigned offset, unsigned selector]
  | .mem _ => impossible
  | .never => some 11
  | .noTrack => { blank with noTrack := true }
  | .once => rep .none
  | .ss => inReg (.plain 2)
  | .ss => segReg .ss
  | .tracked => needing .tracked
  | none => impossible
  | some code =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Writers that only a few general-purpose instructions use. -/
/-- The codes of the two parity conditions stand for always and never. -/
/-- The forms for operands wider than a byte. -/
@[expose] public section
def bitIndex : RegImm sz → Operands := immSource (narrowed 8)
def dfv (g : Guard) : Operands :=
def exchanged : RegMem sz → Operands := rm
def farConstant : FarPointer sz → Operands
def loadableSeg : LoadableSeg → Operands
def portSize (s : Size32Down) : Operands := opSizeOrByte s.size
def registerPair (first second : Gpr) : Operands :=
def rep (r : Rep) : Operands := { blank with rep := some r }
def segReg : Seg → Operands
def sourceCode : SourceCond → Option Nat
def times : Times → Operands
def tracking : Tracking → Operands
def wide (forms : Size16Up → List Form) : Size → List Form
end X86.Encode
module
namespace X86.Encode
open Insn Decode
public import X86.Decode.GeneralField
public import X86.Encode.Field
variable {sz : Size}
