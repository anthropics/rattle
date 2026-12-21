-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Field
public import X86.Decode.SystemField

/-! Writers that only a few x87 and system instructions use. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def stackPos (i : StackPos) : Operands := inRm (.plain i.depth.toNat)

def x87Opcode (bits : Bits 11) : Operands := { blank with recorded := some bits }

def x87Layout : X87Layout → Operands
  | .b16 => opSize .b16
  | .b32 => opSize .b32
