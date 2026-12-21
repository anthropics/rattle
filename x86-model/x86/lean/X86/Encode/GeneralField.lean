-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Field
public import X86.Decode.GeneralField

/-! Writers that only a few general-purpose instructions use. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

variable {sz : Size}

/-- The forms for operands wider than a byte. -/
def wide (forms : Size16Up → List Form) : Size → List Form
  | .b8 => []
  | .b16 => forms .b16
  | .b32 => forms .b32
  | .b64 => forms .b64

def exchanged : RegMem sz → Operands := rm

def registerPair (first second : Gpr) : Operands :=
  { join [vvvvGpr first, rmGpr second, require (first != .rsp && second != .rsp)] with nd := true }

/-- The codes of the two parity conditions stand for always and never. -/
def sourceCode : SourceCond → Option Nat
  | .always => some 10
  | .never => some 11
  | .cond .parityEven | .cond .parityOdd => none
  | .cond c => some (condCode c)

def dfv (g : Guard) : Operands :=
  match sourceCode g.cond with
  | some code =>
    let flags := 8 * flag g.of + 4 * flag g.sf + 2 * flag g.zf + flag g.cf
